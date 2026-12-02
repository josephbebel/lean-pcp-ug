import Slice.BKM.Exact.SpechtEnergy
import Slice.BKM.Exact.DegreeOneStability

/-!
# The balanced-multislice polynomial spectral gap
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames
open scoped BigOperators Classical

noncomputable section

/-- **Appendix theorem** (unconditional polynomial spectral gap). For `n ≥ 2`, every `h`
orthogonal to `1 ⊕ L₁` (encoded as `hconst`/`hL1` below) satisfies
`‖Bh‖² ≥ (2 / ((N-1)(N-2))) ‖h‖²` with `N = 6n`, where `‖·‖²` is the uniform average
`E_{x ∈ V_n}[h(x)²]` (resp. `E_{C ∈ Tcal_n}[(Bh)(C)²]`), consistent with the normalized pairing
used throughout this file. -/
theorem polynomial_spectral_gap (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (hconst : Probability.avgOn (multislice n) h = 0)
    (hL1 : ∀ (i : Fin (wordLen n)) (a : ZMod 3),
        Probability.avgOn (multislice n) (fun x => h x * coordIndicator i a x) = 0) :
    Probability.avgOn (triangleSet n) (fun C => (B n h C) ^ 2)
      ≥ (2 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2))) *
          Probability.avgOn (multislice n) (fun x => (h x) ^ 2) := by
  have hlower := appendix_bkm_disjoint_derivative_lower_bound n hn h hconst hL1
  have hcomparison := appendix_bkm_disjoint_derivative_le_triangle_energy n hn h
  let D : ℝ := Probability.avgOn (appendixDisjointSource (wordLen n))
      (fun z => Probability.avgOn (multislice n) (fun x =>
        (disjointSecondDeriv h z.1.1 z.1.2 z.2.1 z.2.2 x) ^ 2))
  let E : ℝ := Probability.avgOn (multislice n) (fun x => (h x) ^ 2)
  let G : ℝ := Probability.avgOn (triangleSet n) (fun C => (B n h C) ^ 2)
  have hlower' :
      32 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) * E ≤ D := by
    simpa [D, E] using hlower
  have hcomparison' : D ≤ 16 * G := by
    simpa [D, G] using hcomparison
  calc
    2 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) * E =
        (1 / 16 : ℝ) *
          (32 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2)) * E) := by
      ring
    _ ≤ (1 / 16 : ℝ) * D := by
      exact mul_le_mul_of_nonneg_left hlower' (by norm_num)
    _ ≤ (1 / 16 : ℝ) * (16 * G) := by
      exact mul_le_mul_of_nonneg_left hcomparison' (by norm_num)
    _ = G := by ring

/-- The walk operator has a polynomial gap on centered functions with zero degree-one projection. -/
theorem polynomial_walk_spectral_gap (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ)
    (hmean : Probability.avgOn (multislice n) h = 0) (hproj : levelOnePart n h = 0) :
    Probability.avgOn (multislice n) (fun x => h x * T n h x)
      ≥ (-1 / 2 + 1 / (3 * ((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2))) *
        Probability.avgOn (multislice n) (fun x => h x ^ 2) := by
  have hres : levelGtOnePart n h = h := by
    funext x
    simp [levelGtOnePart, hmean, hproj]
  have horth := levelGtOnePart_mem_orthogonal n h
  rw [hres] at horth
  have hcoord (i : Fin (wordLen n)) (a : ZMod 3) :
      Probability.avgOn (multislice n) (fun x => h x * coordIndicator i a x) = 0 := by
    have hv : WithLp.toLp 2 (centeredCoord n i a) ∈ centeredDegreeOneSubspace n :=
      Submodule.subset_span ⟨(i, a), rfl⟩
    have hh := (Submodule.mem_orthogonal' _ _).mp horth _ hv
    rw [PiLp.inner_apply] at hh
    have hz : (∑ x : Vertex n, h x.1 * coordIndicator i a x.1) = 0 := by
      simpa [centeredCoord, coordIndicator, mul_comm] using hh
    rw [avgOn_vertex_sum, hz, zero_div]
  have hgap := polynomial_spectral_gap n hn h hmean hcoord
  have htriangle := triangle_sum_identity (by omega : 1 ≤ n) h
  let G := Probability.avgOn (triangleSet n) (fun C => (B n h C)^2)
  let E := Probability.avgOn (multislice n) (fun x => h x^2)
  let Q := Probability.avgOn (multislice n) (fun x => h x * T n h x)
  have heq : Q + (1 / 2) * E = (1 / 6) * G := by
    have hpoint (x : Vertex n) :
        h x.1 * (T n h x.1 + h x.1 / 2) =
          h x.1 * T n h x.1 + (1 / 2) * h x.1^2 := by ring
    calc
      Q + (1 / 2) * E =
          Probability.avgOn (multislice n) (fun x => h x * (T n h x + h x / 2)) := by
        dsimp only [Q, E]
        simp_rw [avgOn_vertex_sum, hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      _ = _ := htriangle
  change (2 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2))) * E ≤ G at hgap
  have hscaled := mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hsize : 12 ≤ wordLen n := by simpa [wordLen] using Nat.mul_le_mul_left 6 hn
  have hsizeR : (12 : ℝ) ≤ wordLen n := by exact_mod_cast hsize
  have hpos₁ : (wordLen n : ℝ) - 1 ≠ 0 := by linarith
  have hpos₂ : (wordLen n : ℝ) - 2 ≠ 0 := by linarith
  change _ * E ≤ Q
  calc
    _ = (1 / 6) * ((2 / (((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2))) * E) -
        (1 / 2) * E := by
      field_simp
      <;> ring
    _ ≤ (1 / 6) * G - (1 / 2) * E := sub_le_sub_right hscaled _
    _ = Q := by linarith only [heq]

/-- The balanced-multislice stability inequality with its explicit polynomial gap. -/
theorem robust_theorem_polynomial_gap (n : ℕ) (hn : 2 ≤ n)
    (A : Finset (LongCodePoint 3 (wordLen n))) (hA : A ⊆ multislice n) :
    Probability.avgOn (multislice n) (fun x =>
        (if x ∈ A then (1 : ℝ) else 0) * T n (fun y => if y ∈ A then (1 : ℝ) else 0) x)
      ≥ measure n A * (3 * measure n A - 1) / 2 +
        (1 / (3 * ((wordLen n : ℝ) - 1) * ((wordLen n : ℝ) - 2))) *
          Probability.avgOn (multislice n)
            (fun x => (levelGtOnePart n (fun y => if y ∈ A then (1 : ℝ) else 0) x)^2) :=
  robust_theorem_of_spectral_gap n (by omega) _ (polynomial_walk_spectral_gap n hn) A hA

end

end Slice.BKM.Exact
