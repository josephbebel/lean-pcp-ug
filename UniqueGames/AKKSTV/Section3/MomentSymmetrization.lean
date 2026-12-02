import UniqueGames.AKKSTV.Section3.MomentExtension

/-!
# Shift symmetrization of moment solutions (AKKSTV Theorem 3.2)

Averaging a moment solution over simultaneous shifts of all labels gives a moment solution
(`shiftSymmetrizedMoments`) whose singleton vectors are those of the symmetrized vector solution
`shiftSymmetrized L`.  Hence the rounding bound `theorem_3_2_roundedValue_ge` applies to every
feasible solution after symmetrization, with no shift-invariance hypothesis
(`theorem_3_2_symmetrized_roundedValue_ge`).
-/

namespace UniqueGames.AKKSTV

open SDP
open scoped BigOperators InnerProductSpace

noncomputable section

variable {V H : Type*} {k r : ℕ} [DecidableEq V] [NeZero k]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shift every label of a set of vertex–label pairs by `s`; the image still has at most `r`
elements. -/
def shiftMomentIndex (s : ZMod k) (I : {I : Finset (V × ZMod k) // I.card ≤ r}) :
    {I : Finset (V × ZMod k) // I.card ≤ r} :=
  ⟨I.val.image (fun p => (p.1, p.2 + s)), Finset.card_image_le.trans I.property⟩

/-- The moment vector of `I` in the symmetrized solution: `k^{-1/2} (y_{I + s})_{s ∈ ZMod k}` in the
Hilbert direct sum of `k` copies of `H`. -/
def shiftMomentVec (Y : MomentVectors (V × ZMod k) r H)
    (I : {I : Finset (V × ZMod k) // I.card ≤ r}) :
    PiLp 2 (fun _ : ZMod k => H) :=
  (Real.sqrt (k : ℝ))⁻¹ • WithLp.toLp 2 (fun s => Y.vec (shiftMomentIndex s I))

/-- The full moment Gram matrix is the average of the shifted Gram matrices. -/
theorem shiftMomentVec_inner (Y : MomentVectors (V × ZMod k) r H) (I J) :
    ⟪shiftMomentVec Y I, shiftMomentVec Y J⟫_ℝ =
      (k : ℝ)⁻¹ * ∑ s : ZMod k,
        ⟪Y.vec (shiftMomentIndex s I), Y.vec (shiftMomentIndex s J)⟫_ℝ := by
  unfold shiftMomentVec
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  rfl

/-- The shift-symmetrized moment solution.  It satisfies the union constraints and `‖x_∅‖² = 1`
because each shifted family does. -/
def shiftSymmetrizedMoments (Y : MomentVectors (V × ZMod k) r H) :
    MomentVectors (V × ZMod k) r (PiLp 2 (fun _ : ZMod k => H)) where
  vec := shiftMomentVec Y
  union_inner I J I' J' h := by
    rw [shiftMomentVec_inner, shiftMomentVec_inner]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    apply Y.union_inner
    change I.val.image _ ∪ J.val.image _ = I'.val.image _ ∪ J'.val.image _
    rw [← Finset.image_union, ← Finset.image_union, h]
  empty_norm := by
    rw [← real_inner_self_eq_norm_sq, shiftMomentVec_inner]
    simp only [shiftMomentIndex, Finset.image_empty, real_inner_self_eq_norm_sq,
      Y.empty_norm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne k))

/-- The higher-order symmetrization has exactly the singleton vectors
of the ordinary vector symmetrization. -/
theorem shiftSymmetrizedMoments_singleton [Fintype V] (hr : 1 ≤ r)
    (L : VectorLabeling V (ZMod k) H) (Y : MomentVectors (V × ZMod k) r H)
    (hsingle : ∀ u i, Y.vec ⟨{(u, i)}, by simp [hr]⟩ = L.vec u i) (u : V) (i : ZMod k) :
    (shiftSymmetrizedMoments Y).vec ⟨{(u, i)}, by simp [hr]⟩ =
      (shiftSymmetrized L).vec u i := by
  change shiftMomentVec Y _ = shiftSymmetrizedVec L u i
  unfold shiftMomentVec shiftSymmetrizedVec
  congr 2
  funext s
  simp only [shiftMomentIndex, Finset.image_singleton]
  exact hsingle u (i + s)

/-- The rounding bound of Theorem 3.2 without a shift-invariance hypothesis: for a regular
translation game with `z_r > 0`, a labeling of value `1 − ε`, and a vector solution `L` whose
singleton vectors are those of a moment solution `Y`, the rounding of `shiftSymmetrized L` has
expected value at least `1 − 3η − 6(η + 2ε)/z_r`, where `η` is the defect of `L` (symmetrization
does not change it). -/
theorem theorem_3_2_symmetrized_roundedValue_ge [Fintype V] [Nonempty V] (hr : 1 ≤ r)
    (U : UGInstance V (ZMod k)) (L : VectorLabeling V (ZMod k) H)
    (Y : MomentVectors (V × ZMod k) r H)
    (hsingle : ∀ u i, Y.vec ⟨{(u, i)}, by simp [hr]⟩ = L.vec u i)
    (hgame : IsTranslationGame U) (hreg : HasUniformVertexMarginals U)
    (hz : 0 < cutMomentValue U r hr) (Λ : V → ZMod k)
    {ε : ℝ} (hvalue : U.value Λ = 1 - ε) :
    1 - 3 * U.sdpDefect L -
      6 * (U.sdpDefect L + 2 * ε) / cutMomentValue U r hr ≤
        U.roundedValue (shiftSymmetrized L) := by
  have hround := theorem_3_2_roundedValue_ge hr U (shiftSymmetrized L)
    (shiftSymmetrizedMoments Y) (shiftSymmetrizedMoments_singleton hr L Y hsingle)
    (shiftSymmetrized_isShiftInvariant L) hgame hreg hz Λ hvalue
  rw [shiftSymmetrized_sdpDefect U L hgame] at hround
  exact hround

end
end UniqueGames.AKKSTV
