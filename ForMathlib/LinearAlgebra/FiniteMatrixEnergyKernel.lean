import ForMathlib.LinearAlgebra.FiniteMatrixEnergy
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Energy comparison from kernel containment

Let `K a` (`a ∈ A`) and `L b` (`b ∈ B`) be finite families of real linear functionals on `V`. If
every `K a` vanishes on the common kernel of the `L b`, then each `K a` is a linear combination
of the `L b` (`exists_matrix_of_iInf_ker_le_ker`), and Cauchy–Schwarz gives a constant `C > 0`
with `∑_a (K a v)² ≤ C · ∑_b (L b v)²` for all `v`
(`exists_finiteVectorEnergy_le_of_iInf_ker_le_ker`). This is the linear algebra used to compare
block influences with individual influences.
-/

namespace ForMathlib

open scoped BigOperators

noncomputable section

variable {V A B : Type*}
variable [AddCommGroup V] [Module ℝ V]
variable [Fintype A] [Fintype B]

omit [Fintype A] in
/--
If every functional `K a` vanishes on the common kernel of the family `L`, then there is a
matrix `M` with `K a = ∑_b M a b • L b` for every `a`.
-/
theorem exists_matrix_of_iInf_ker_le_ker
    (K : A → V →ₗ[ℝ] ℝ) (L : B → V →ₗ[ℝ] ℝ)
    (hker : ∀ a : A, ⨅ b : B, LinearMap.ker (L b) ≤ LinearMap.ker (K a)) :
    ∃ M : A → B → ℝ,
      ∀ a : A, K a = ∑ b : B, M a b • L b := by
  classical
  have hspan :
      ∀ a : A, ∃ Mrow : B → ℝ, ∑ b : B, Mrow b • L b = K a := by
    intro a
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (mem_span_of_iInf_ker_le_ker (L := L) (K := K a) (hker a))
  choose M hM using hspan
  exact ⟨M, fun a => (hM a).symm⟩

/--
If every functional `K a` vanishes on the common kernel of the family `L`, then there is `C > 0`
with `∑_a (K a v)² ≤ C · ∑_b (L b v)²` for every `v`.
-/
theorem exists_finiteVectorEnergy_le_of_iInf_ker_le_ker
    (K : A → V →ₗ[ℝ] ℝ) (L : B → V →ₗ[ℝ] ℝ)
    (hker : ∀ a : A, ⨅ b : B, LinearMap.ker (L b) ≤ LinearMap.ker (K a)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ v : V,
        finiteVectorEnergy (fun a : A => K a v)
          ≤ C * finiteVectorEnergy (fun b : B => L b v) := by
  classical
  rcases exists_matrix_of_iInf_ker_le_ker K L hker with ⟨M, hM⟩
  let C : ℝ := finiteMatrixEnergy M + 1
  have hC_pos : 0 < C := by
    have hM_nonneg : 0 ≤ finiteMatrixEnergy M :=
      finiteMatrixEnergy_nonneg M
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro v
  have happly :
      (fun a : A => K a v)
        =
      finiteMatrixApply M (fun b : B => L b v) := by
    funext a
    have hrow := LinearMap.congr_fun (hM a) v
    calc
      K a v
          =
        (∑ b : B, M a b • L b) v := by
          rw [hM a]
      _ =
        ∑ b : B, M a b * L b v := by
          simp [LinearMap.sum_apply]
  rw [happly]
  have hbase :=
    finiteMatrixApply_energy_le_matrixEnergy_mul
      M (fun b : B => L b v)
  have henergy_nonneg :
      0 ≤ finiteVectorEnergy (fun b : B => L b v) :=
    finiteVectorEnergy_nonneg (fun b : B => L b v)
  exact hbase.trans
    (mul_le_mul_of_nonneg_right (by simp [C]) henergy_nonneg)

end

end ForMathlib
