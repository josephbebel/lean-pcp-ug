import Slice.Harmonic.Equivariant.Kernels
import Slice.Harmonic.Equivariant.Diagonalization
import Slice.Fourier.EdegDimension
import Mathlib.LinearAlgebra.Trace

/-!
# Diagonal of the degree projection on the slice

For `0 < d` and `2d ≤ n`, the degree-`d` projection `degreeProjOp d` on functions on `Slice n d`
has trace `choose n d - choose n (d-1)` (the dimension of the top eigenspace,
`trace_degreeProjOp`), and by `S_n`-symmetry all its diagonal entries are equal, so each is
`(choose n d - choose n (d-1)) / choose n d` (`degreeProjOp_delta_self_eq_choose_ratio`).
-/

open Finset

namespace Slice

open BigOperators Real Slice.Fourier

namespace MonomialInvariance

open scoped BigOperators

open SliceKernel SnCommutant

variable {n d : ℕ} [DecidableEq (Fin n)]

local notation "EndSlice" => (Slice n d → ℝ) →ₗ[ℝ] (Slice n d → ℝ)

/-- The trace of an operator on functions on `Slice n r` is the sum of its diagonal entries
`(A δ_T)(T)` in the delta basis. -/
lemma trace_eq_sum_delta_diag {n r : ℕ} [DecidableEq (Fin n)]
    (A : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)) :
    LinearMap.trace ℝ (Slice n r → ℝ) A =
      ∑ T : Slice n r, A (SliceKernel.delta (n := n) (r := r) T) T := by
  classical
  -- Use the coordinate basis on functions (`Pi.basisFun`), which is exactly the delta basis.
  -- Then the matrix diagonal entry at `T` is `(A (delta T)) T`.
  calc
    LinearMap.trace ℝ (Slice n r → ℝ) A
        = (LinearMap.toMatrix (Pi.basisFun ℝ (Slice n r)) (Pi.basisFun ℝ (Slice n r)) A).trace := by
            simpa using
              (LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Slice n r)) A)
    _ = ∑ T : Slice n r,
          (LinearMap.toMatrix (Pi.basisFun ℝ (Slice n r)) (Pi.basisFun ℝ (Slice n r)) A) T T := by
          rfl
    _ = ∑ T : Slice n r, A (SliceKernel.delta (n := n) (r := r) T) T := by
          refine Fintype.sum_congr
            (fun T : Slice n r =>
              (LinearMap.toMatrix (Pi.basisFun ℝ (Slice n r)) (Pi.basisFun ℝ (Slice n r)) A) T T)
            (fun T : Slice n r => A (SliceKernel.delta (n := n) (r := r) T) T) ?_
          intro T
          have hsingle :
              Pi.single T (1 : ℝ) = SliceKernel.delta (n := n) (r := r) T := by
            ext U
            simp [SliceKernel.delta, Pi.single_apply]
          calc
            (LinearMap.toMatrix (Pi.basisFun ℝ (Slice n r)) (Pi.basisFun ℝ (Slice n r)) A) T T
                = A (Pi.single T (1 : ℝ)) T := by
                    rw [LinearMap.toMatrix_apply]
                    rw [Pi.basisFun_repr]
                    simp [Pi.basisFun_apply]
            _ = A (SliceKernel.delta (n := n) (r := r) T) T := by
                  simp [hsingle]

/-- For `0 < d` and `2d ≤ n`, the degree-`d` projection on `Slice n d` has trace
`choose n d - choose n (d-1)`, the dimension of its range `Edeg n d d`. -/
lemma trace_degreeProjOp (hdpos : 0 < d) (hdn : 2 * d ≤ n) :
    LinearMap.trace ℝ (Slice n d → ℝ) (degreeProjOp (n := n) (r := d) d)
      = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance mismatch).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hd_lt_n : d < n := by
    have : d + d ≤ n := by simpa [two_mul] using hdn
    have hd_lt : d < d + d := by omega
    exact lt_of_lt_of_le hd_lt this
  have hr : 0 < d := hdpos
  have hrn : d < n := hd_lt_n
  have hd_le_nd : d ≤ n - d := by
    have : d + d ≤ n := by simpa [two_mul] using hdn
    exact Nat.le_sub_of_add_le this
  have hs : d ≤ maxDeg n d := by
    simp [maxDeg, Nat.min_eq_left hd_le_nd]
  have : Nonempty (Slice n d) := ⟨⟨baseSet n d, _root_.Slice.Fourier.baseSet_card n d hdpos hd_lt_n⟩⟩
  -- `degreeProjOp d` is a projection onto `Edeg n d d`.
  have hproj : LinearMap.IsProj (_root_.Slice.Fourier.Edeg n d d)
      (degreeProjOp (n := n) (r := d) d) := by
    refine LinearMap.IsProj.mk ?_ ?_
    · intro f
      -- Range is in the eigenspace.
      simpa [degreeProjOp_apply] using (degreeProj_mem_Edeg (n := n) (r := d) hr hrn d hs f)
    · intro f hf
      -- Fixes the eigenspace.
      have h :=
        degreeProjOp_apply_of_mem_Edeg (n := n) (r := d) hr hrn d d hs hs f hf
      simpa using (by simpa [ite_eq_left rfl] using h)
  -- Trace of a projection equals the dimension of the projected subspace.
  have htrace := LinearMap.IsProj.trace (R := ℝ) (M := (Slice n d → ℝ)) (p := _root_.Slice.Fourier.Edeg n d d) hproj
  -- Identify the finrank using the Johnson spectrum formula.
  have hEdeg_fin :
      (Module.finrank ℝ (_root_.Slice.Fourier.Edeg n d d) : ℝ) = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
    cases d with
    | zero => cases hdpos
    | succ d' =>
      have hr' : 0 < d' + 1 := by omega
      have hrn' : d' + 1 < n := by simpa using hrn
      have hd_le_nd' : d' + 1 ≤ n - (d' + 1) := by
        have : (d' + 1) + (d' + 1) ≤ n := by simpa [two_mul] using hdn
        exact Nat.le_sub_of_add_le this
      have hfinNat :
          Module.finrank ℝ (_root_.Slice.Fourier.Edeg n (d' + 1) (d' + 1)) =
            Nat.choose n (d' + 1) - Nat.choose n d' := by
        refine finrank_Edeg_succ_spectral (m := n) (k := d' + 1) (d := d') hr' hrn' ?_
        simp [Nat.min_eq_left hd_le_nd']
      have hd'_lt_half : d' < n / 2 := by
        have hle_div : d' + 1 ≤ n / 2 := by
          have : (d' + 1) * 2 ≤ n := by
            simpa [Nat.mul_comm] using hdn
          exact (Nat.le_div_iff_mul_le (k := 2) (x := d' + 1) (y := n) (by decide)).2 this
        exact lt_of_lt_of_le (Nat.lt_succ_self d') hle_div
      have hchoose_mono : Nat.choose n d' ≤ Nat.choose n (d' + 1) :=
        Nat.choose_le_succ_of_lt_half_left (r := d') (n := n) hd'_lt_half
      have hcast_sub :
          ((Nat.choose n (d' + 1) - Nat.choose n d' : ℕ) : ℝ) =
            (Nat.choose n (d' + 1) : ℝ) - (Nat.choose n d' : ℝ) :=
        Nat.cast_sub (R := ℝ) hchoose_mono
      have hfinR :
          (Module.finrank ℝ (_root_.Slice.Fourier.Edeg n (d' + 1) (d' + 1)) : ℝ) =
            ((Nat.choose n (d' + 1) - Nat.choose n d' : ℕ) : ℝ) :=
        congrArg (fun t : ℕ => (t : ℝ)) hfinNat
      simpa [hcast_sub, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hfinR
  simpa [hEdeg_fin] using htrace

/-- For `0 < d` and `2d ≤ n`, every diagonal entry of the degree-`d` projection on `Slice n d`
equals `(choose n d - choose n (d-1)) / choose n d`. The projection commutes with `S_n`, so it is
a kernel operator and its diagonal is constant; the trace formula `trace_degreeProjOp` gives the
value. -/
lemma degreeProjOp_delta_self_eq_choose_ratio (hdpos : 0 < d) (hdn : 2 * d ≤ n) (T : Slice n d) :
    degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) T) T =
      (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
  classical
  -- Normalize `DecidableEq (Fin n)` to the canonical instance (avoids instance mismatch).
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hd_lt_n : d < n := by
    have : d + d ≤ n := by simpa [two_mul] using hdn
    have hd_lt : d < d + d := by omega
    exact lt_of_lt_of_le hd_lt this
  have : Nonempty (Slice n d) := ⟨⟨baseSet n d, _root_.Slice.Fourier.baseSet_card n d hdpos hd_lt_n⟩⟩
  -- Use the kernel form `A = op k` for the Sn-equivariant operator `degreeProjOp d`.
  have hA :
      SliceKernel.IsSnEquivariant (n := n) (r := d) (degreeProjOp (n := n) (r := d) d) := by
    simpa using snEquivariant_degreeProjOp (n := n) (r := d) d
  rcases SliceKernel.exists_k_eq_op_of_isSnEquivariant (n := n) (r := d)
      (A := degreeProjOp (n := n) (r := d) d) hA with ⟨k, hk⟩
  -- Diagonal entries are constant and equal to `k d`.
  have hdiag : degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) T) T = k d := by
    -- `op k (delta T) T = k (|T ∩ T|) = k d`.
    rw [hk]
    simp [SliceKernel.op_apply, SliceKernel.delta, Finset.inter_self, T.2]
  -- Compute `k d` using the trace.
  have htrace :
      LinearMap.trace ℝ (Slice n d → ℝ) (degreeProjOp (n := n) (r := d) d) =
        (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := trace_degreeProjOp (n := n) (d := d) hdpos hdn
  -- Express trace as the sum of diagonal entries in the `delta` basis.
  have htrace_sum :
      LinearMap.trace ℝ (Slice n d → ℝ) (degreeProjOp (n := n) (r := d) d)
        =
        ∑ U : Slice n d,
          degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) U) U := by
    simpa using trace_eq_sum_delta_diag (A := degreeProjOp (n := n) (r := d) d)
  -- All diagonal entries are `k d`.
  have hsum_const :
      (∑ U : Slice n d,
          degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) U) U) =
        (Fintype.card (Slice n d) : ℝ) * k d := by
    classical
    have : ∀ U : Slice n d,
        degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) U) U = k d := by
      intro U
      rw [hk]
      simp [SliceKernel.op_apply, SliceKernel.delta, Finset.inter_self, U.2]
    calc
      (∑ U : Slice n d, degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) U) U)
          = ∑ _U : Slice n d, k d := by
              simp [this]
      _ = (Fintype.card (Slice n d) : ℝ) * k d := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  -- Solve for `k d` and substitute.
  have hcard_ne : (Fintype.card (Slice n d) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Slice n d) := Fintype.card_pos
    exact Nat.cast_ne_zero.2 (ne_of_gt this)
  have hk_d :
      k d =
        (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Fintype.card (Slice n d) : ℝ) := by
    have : (Fintype.card (Slice n d) : ℝ) * k d =
        (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
      calc
        (Fintype.card (Slice n d) : ℝ) * k d
            = ∑ U : Slice n d,
                degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) U) U := by
                simpa using hsum_const.symm
        _ = LinearMap.trace ℝ (Slice n d → ℝ) (degreeProjOp (n := n) (r := d) d) := by
              simp [htrace_sum]
        _ = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := htrace
    have hmul : k d * (Fintype.card (Slice n d) : ℝ) =
        (Nat.choose n d - Nat.choose n (d - 1) : ℝ) := by
      simpa [mul_comm] using this
    exact (eq_div_iff hcard_ne).2 hmul
  -- Identify `Fintype.card (Slice n d)` with `choose n d`.
  have hcard_choose : (Fintype.card (Slice n d) : ℝ) = (Nat.choose n d : ℝ) := by
    exact congrArg (fun t : ℕ => (t : ℝ)) (card_slice n d)
  calc
    degreeProjOp (n := n) (r := d) d (SliceKernel.delta (n := n) (r := d) T) T
        = k d := hdiag
    _ = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Fintype.card (Slice n d) : ℝ) := hk_d
    _ = (Nat.choose n d - Nat.choose n (d - 1) : ℝ) / (Nat.choose n d : ℝ) := by
          simp []

end MonomialInvariance

end Slice
