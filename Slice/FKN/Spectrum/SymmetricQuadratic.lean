import Slice.FKN.Spectrum.QuadraticLayers

/-!
# The symmetric quadratic transposition eigenspace

Add a quadratic coordinate product to the product with the two
coordinates exchanged, and project away the affine coordinate
functions. These vectors span the entire eigenspace at `2(n - 1)`
when `n ≥ 3`.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open WithLp

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- The symmetric quadratic coordinate products after removing the affine part. -/
def symmetricQuadraticSpan (κ : Fin c → ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Multislice n c κ)) :=
  Submodule.span ℝ (Set.range (fun p : (Fin n × Fin c) × (Fin n × Fin c) =>
    (affineCoordinateSpan κ)ᗮ.starProjection
      (toLp 2 (coordIndicator p.1.1 p.1.2 * coordIndicator p.2.1 p.2.2) +
       toLp 2 (coordIndicator p.2.1 p.1.2 * coordIndicator p.1.1 p.2.2))))

theorem symmetricQuadraticSpan_le_eigenspace (hn : 2 ≤ n) (hsum : ∑ i, κ i = n) :
    symmetricQuadraticSpan (n := n) κ ≤
      Module.End.eigenspace (transpositionLaplacianLp κ) (2 * ((n : ℝ) - 1)) := by
  let T := transpositionLaplacianLp (n := n) κ
  let A := affineCoordinateSpan (n := n) κ
  let P := Aᗮ.starProjection
  let a : ℝ := 2 * ((n : ℝ) - 1)
  have hs := transpositionLaplacianLp_isSymmetric hn hsum
  have hproj (x : EuclideanSpace ℝ (Multislice n c κ)) : P (T x) = T (P x) :=
    hs.starProjection_apply_comm_of_invariant
      (fun _ hx => hs.mem_orthogonal_of_invariant
        (fun _ hy => transpositionLaplacianLp_mem_affineCoordinateSpan hn hy) hx) x
  rw [symmetricQuadraticSpan, Submodule.span_le]
  rintro _ ⟨⟨⟨j, i⟩, ⟨k, l⟩⟩, rfl⟩
  let q : EuclideanSpace ℝ (Multislice n c κ) := toLp 2 (coordIndicator j i * coordIndicator k l)
  let r : EuclideanSpace ℝ (Multislice n c κ) := toLp 2 (coordIndicator k i * coordIndicator j l)
  apply Module.End.mem_eigenspace_iff.2
  change T (P (q + r)) = a • P (q + r)
  by_cases hjk : j = k
  · have hq : q ∈ A := by
      dsimp only [q]
      rw [← hjk]
      exact coordIndicator_mul_same_mem_affineCoordinateSpan j i l
    have heq : q = r := by simp [q, r, hjk]
    have hz : P (q + r) = 0 := A.starProjection_orthogonal_apply_eq_zero
      (A.add_mem hq (heq ▸ hq))
    rw [hz, map_zero, smul_zero]
  · have hq : T q - ((2 * (n : ℝ) - 1) • q - r) ∈ A :=
      transpositionLaplacianLp_pair_mod_affine hn hjk i l
    have hr : T r - ((2 * (n : ℝ) - 1) • r - q) ∈ A :=
      transpositionLaplacianLp_pair_mod_affine hn (Ne.symm hjk) i l
    have hmem : T (q + r) - a • (q + r) ∈ A := by
      convert A.add_mem hq hr using 1
      rw [map_add]
      dsimp [a]
      module
    have hzero : P (T (q + r) - a • (q + r)) = 0 :=
      A.starProjection_orthogonal_apply_eq_zero hmem
    rw [map_sub, map_smul, hproj] at hzero
    exact sub_eq_zero.1 hzero

theorem eigenspace_le_symmetricQuadraticSpan (hn : 3 ≤ n) (hsum : ∑ i, κ i = n) :
    Module.End.eigenspace (transpositionLaplacianLp (n := n) κ) (2 * ((n : ℝ) - 1)) ≤
      symmetricQuadraticSpan κ := by
  let E := EuclideanSpace ℝ (Multislice n c κ)
  let T := transpositionLaplacianLp (n := n) κ
  let A := affineCoordinateSpan (n := n) κ
  let S := symmetricQuadraticSpan (n := n) κ
  let P := Aᗮ.starProjection
  let a : ℝ := 2 * ((n : ℝ) - 1)
  let b : ℝ := 2 * (n : ℝ)
  let D : Module.End ℝ E := b • LinearMap.id - T
  have hD (x : E) : D x = b • x - T x := rfl
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ha₀ : a ≠ 0 := by dsimp [a]; linarith
  have han : a ≠ (n : ℝ) := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  intro x hx
  have heig : T x = a • x := Module.End.mem_eigenspace_iff.1 hx
  have hQ : x ∈ quadraticCoordinateSpan κ :=
    eigenspace_transpositionLaplacianLp_le_quadratic_of_lt hn hsum hab hx
  have hA : x ∈ Aᗮ :=
    transpositionLaplacianLp_eigen_orthogonal_affine (by omega) hsum ha₀ han heig
  have himage : quadraticCoordinateSpan κ ≤ S.comap (P.toLinearMap.comp D) := by
    unfold quadraticCoordinateSpan
    apply sup_le
    · intro y hy
      have hmem : D y ∈ A := by
        rw [hD]
        exact A.sub_mem (A.smul_mem b hy) (transpositionLaplacianLp_mem_affineCoordinateSpan (by omega) hy)
      change P (D y) ∈ S
      rw [A.starProjection_orthogonal_apply_eq_zero hmem]
      exact S.zero_mem
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨j, i⟩, ⟨k, l⟩⟩, rfl⟩
      let q : E := toLp 2 (coordIndicator j i * coordIndicator k l)
      let r : E := toLp 2 (coordIndicator k i * coordIndicator j l)
      change P (D q) ∈ S
      by_cases hjk : j = k
      · have hq : q ∈ A := by
          dsimp only [q]
          rw [← hjk]
          exact coordIndicator_mul_same_mem_affineCoordinateSpan j i l
        have hmem : D q ∈ A := by
          rw [hD]
          exact A.sub_mem (A.smul_mem b hq)
            (transpositionLaplacianLp_mem_affineCoordinateSpan (by omega) hq)
        rw [A.starProjection_orthogonal_apply_eq_zero hmem]
        exact S.zero_mem
      · have hq : T q - ((2 * (n : ℝ) - 1) • q - r) ∈ A :=
          transpositionLaplacianLp_pair_mod_affine (by omega) hjk i l
        have hmem : D q - (q + r) ∈ A := by
          convert A.neg_mem hq using 1
          rw [hD]
          dsimp [b]
          module
        have hzero : P (D q - (q + r)) = 0 :=
          A.starProjection_orthogonal_apply_eq_zero hmem
        rw [map_sub] at hzero
        rw [sub_eq_zero.1 hzero]
        exact Submodule.subset_span (Set.mem_range_self ((j, i), (k, l)))
  have hmem : P (D x) ∈ S := himage hQ
  have hscale : D x = (b - a) • x := by rw [hD, heig, sub_smul]
  have hp : P x = x := Submodule.starProjection_eq_self_iff.2 hA
  rw [hscale, map_smul, hp] at hmem
  exact (S.smul_mem_iff (sub_ne_zero.2 hab.ne')).1 hmem

/-- The global eigenspace at `2(n - 1)` is generated by centered
symmetric quadratic coordinate products. -/
theorem symmetricQuadraticSpan_eq_eigenspace (hn : 3 ≤ n) (hsum : ∑ i, κ i = n) :
    symmetricQuadraticSpan (n := n) κ =
      Module.End.eigenspace (transpositionLaplacianLp κ) (2 * ((n : ℝ) - 1)) :=
  le_antisymm (symmetricQuadraticSpan_le_eigenspace (by omega) hsum)
    (eigenspace_le_symmetricQuadraticSpan hn hsum)

end Slice.FKN
