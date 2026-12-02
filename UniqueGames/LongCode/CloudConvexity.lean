import UniqueGames.LongCode.CloudInfluence
import UniqueGames.LongCode.PermutationFourier
import Mathlib.Algebra.Order.Chebyshev

/-!
# Convexity of low-degree influence under cloud averaging

The Fourier coefficients of a cloud average are the averages of the permuted neighbour
coefficients (`longCodeFourierCoeffReal_cloud_eq_avg`), so by convexity of `normSq` the
low-degree influence of the cloud average at a coordinate is at most the average of the
neighbours' low-degree influences (`longCodeLowDegreeInfluence_cloud_le_avg`,
`longCodeLowDegreeInfluence_cloud_le_neighborAvg`).
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- `|avg z|² ≤ avg |z|²` for a family of complex numbers indexed by `Fin D`. -/
theorem complex_normSq_avg_le_avg_normSq
    {D : ℕ} (z : Fin D → ℂ) :
    Complex.normSq (((Fintype.card (Fin D) : ℂ)⁻¹) * ∑ k : Fin D, z k)
      ≤
    Probability.avg (fun k : Fin D => Complex.normSq (z k)) := by
  by_cases hD : D = 0
  · subst hD
    simp [Probability.avg]
  have hcard_pos_nat : 0 < Fintype.card (Fin D) := by
    simpa [Fintype.card_fin] using Nat.pos_of_ne_zero hD
  have hcard_ne_real : (Fintype.card (Fin D) : ℝ) ≠ 0 := by
    exact_mod_cast hcard_pos_nat.ne'
  have hcard_ne_complex : (Fintype.card (Fin D) : ℂ) ≠ 0 := by
    exact_mod_cast hcard_pos_nat.ne'
  calc
    Complex.normSq (((Fintype.card (Fin D) : ℂ)⁻¹) * ∑ k : Fin D, z k)
      =
    ((((∑ k : Fin D, (z k).re) / Fintype.card (Fin D)) : ℝ) ^ 2) +
      ((((∑ k : Fin D, (z k).im) / Fintype.card (Fin D)) : ℝ) ^ 2) := by
        simp [Complex.normSq, div_eq_mul_inv, sq]
        field_simp [hcard_ne_real, hcard_ne_complex]
    _ ≤
    ((∑ k : Fin D, (z k).re ^ 2) / Fintype.card (Fin D)) +
      ((∑ k : Fin D, (z k).im ^ 2) / Fintype.card (Fin D)) := by
        gcongr
        · simpa using
            (sum_div_card_sq_le_sum_sq_div_card (s := (Finset.univ : Finset (Fin D)))
              (f := fun k : Fin D => (z k).re))
        · simpa using
            (sum_div_card_sq_le_sum_sq_div_card (s := (Finset.univ : Finset (Fin D)))
              (f := fun k : Fin D => (z k).im))
    _ =
    Probability.avg (fun k : Fin D => Complex.normSq (z k)) := by
        unfold Probability.avg
        rw [Fintype.card_fin, ← add_div, ← Finset.sum_add_distrib]
        simp [Complex.normSq, sq]

/-- The fiber indicator `1_{F_v = a}` of the `k`-th neighbour `v` of `u`, with coordinates
permuted by the edge permutation `G.edgePerm u k`; the cloud fiber of `u` is the average of
these over `k`. -/
def longCodeCloudPermutedFiber
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (k : Fin D) (a : LongCodeValue q) : LongCodeRealFunc q R :=
  longCodePermuteRealFunc (q := q) (R := R) (G.edgePerm u k)
    (longCodeFiber (F (G.edgeVertex u k)) a)

theorem longCodeFourierCoeffReal_cloud_eq_avg
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (a : LongCodeValue q) (α : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R)
        (longCodeCloudFiber (q := q) G F u a) α
      =
    ((Fintype.card (Fin D) : ℂ)⁻¹) *
      ∑ k : Fin D,
        longCodeFourierCoeffReal (q := q) (R := R)
          (longCodeCloudPermutedFiber (q := q) G F u k a) α := by
  unfold longCodeFourierCoeffReal longCodeFourierCoeff longCodeComplexify
    longCodeCloudFiber longCodeCloudPermutedFiber longCodePermuteRealFunc Probability.avg
  have hD : D ≠ 0 := NeZero.ne D
  have hcard_ne_complex : (D : ℂ) ≠ 0 := by
    exact_mod_cast hD
  rw [Fintype.card_fin]
  have havg_cast (x : LongCodePoint q R) :
      (((∑ k : Fin D,
            longCodeFiber (F (G.edgeVertex u k)) a
              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) / D : ℝ) : ℂ)
        =
      ((D : ℂ)⁻¹) *
        ∑ k : Fin D,
          (longCodeFiber (F (G.edgeVertex u k)) a
            (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x) : ℂ) := by
    simp [div_eq_mul_inv, mul_comm]
  simp_rw [havg_cast]
  calc
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ x : LongCodePoint q R,
          (((D : ℂ)⁻¹) *
              ∑ k : Fin D,
                ↑(longCodeFiber (F (G.edgeVertex u k)) a
                  (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x))) *
            conj (longCodeChar (q := q) α x)
      =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
      ∑ x : LongCodePoint q R,
        ((D : ℂ)⁻¹) *
          ∑ k : Fin D,
            ↑(longCodeFiber (F (G.edgeVertex u k)) a
              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) *
              conj (longCodeChar (q := q) α x) := by
        refine congrArg (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * ·) ?_
        refine Finset.sum_congr rfl ?_
        intro x hx
        calc
          (((D : ℂ)⁻¹) *
                ∑ k : Fin D,
                  ↑(longCodeFiber (F (G.edgeVertex u k)) a
                    (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x))) *
              conj (longCodeChar (q := q) α x)
            =
          ((D : ℂ)⁻¹) *
            ((∑ k : Fin D,
                ↑(longCodeFiber (F (G.edgeVertex u k)) a
                  (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x))) *
              conj (longCodeChar (q := q) α x)) := by
                ring
          _ =
          ((D : ℂ)⁻¹) *
            ∑ k : Fin D,
              ↑(longCodeFiber (F (G.edgeVertex u k)) a
                (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) *
                conj (longCodeChar (q := q) α x) := by
                rw [Finset.sum_mul]
    _ =
    ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) * (D : ℂ)⁻¹ *
        ∑ x : LongCodePoint q R,
          ∑ k : Fin D,
            ↑(longCodeFiber (F (G.edgeVertex u k)) a
              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) *
              conj (longCodeChar (q := q) α x) := by
        rw [← Finset.mul_sum]
        ring
    _ =
    ((D : ℂ)⁻¹) *
      (((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
        ∑ k : Fin D,
          ∑ x : LongCodePoint q R,
            ↑(longCodeFiber (F (G.edgeVertex u k)) a
              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) *
              conj (longCodeChar (q := q) α x)) := by
        rw [Finset.sum_comm]
        ring
    _ =
    ((D : ℂ)⁻¹) *
      ∑ k : Fin D,
        ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
          ∑ x : LongCodePoint q R,
            ↑(longCodeFiber (F (G.edgeVertex u k)) a
              (longCodePermutePoint (q := q) (R := R) (G.edgePerm u k) x)) *
              conj (longCodeChar (q := q) α x) := by
        rw [Finset.mul_sum]

/-- The degree-`≤ L` influence of coordinate `i` on the cloud fiber of `u` is at most the average
over neighbours of the influence of `i` on the permuted neighbour fibers. -/
theorem longCodeLowDegreeInfluence_cloud_le_avg
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (a : LongCodeValue q) (L : ℕ) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeCloudFiber (q := q) G F u a) i
      ≤
    Probability.avg (fun k : Fin D =>
      longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeCloudPermutedFiber (q := q) G F u k a) i) := by
  unfold longCodeLowDegreeInfluence Probability.avg
  let mid : ℝ :=
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L))
      (fun α =>
        (Finset.sum Finset.univ
          (fun k : Fin D =>
            Complex.normSq
              (longCodeFourierCoeffReal (q := q) (R := R)
                (longCodeCloudPermutedFiber (q := q) G F u k a) α))) /
          Fintype.card (Fin D))
  have hbound :
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L))
        (fun α =>
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R)
              (longCodeCloudFiber (q := q) G F u a) α))
        ≤ mid := by
    unfold mid
    refine Finset.sum_le_sum ?_
    intro α hα
    rw [longCodeFourierCoeffReal_cloud_eq_avg (q := q) (R := R) (D := D) G F u a α]
    exact complex_normSq_avg_le_avg_normSq
      (z := fun k : Fin D =>
        longCodeFourierCoeffReal (q := q) (R := R)
          (longCodeCloudPermutedFiber (q := q) G F u k a) α)
  have hmid :
      mid =
        Probability.avg (fun k : Fin D =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudPermutedFiber (q := q) G F u k a) i) := by
    unfold mid Probability.avg longCodeLowDegreeInfluence
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
  exact le_trans hbound (le_of_eq hmid)

/-- The degree-`≤ L` influence of coordinate `i` on the cloud fiber of `u` is at most the average
over neighbours `v = G.edgeVertex u k` of the influence of coordinate `G.edgePerm u k i` on the
fiber of `F_v`. -/
theorem longCodeLowDegreeInfluence_cloud_le_neighborAvg
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (a : LongCodeValue q) (L : ℕ) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeCloudFiber (q := q) G F u a) i
      ≤
    Probability.avg (fun k : Fin D =>
      longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeFiber (F (G.edgeVertex u k)) a)
        ((G.edgePerm u k) i)) := by
  calc
    longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeCloudFiber (q := q) G F u a) i
      ≤
    Probability.avg (fun k : Fin D =>
      longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeCloudPermutedFiber (q := q) G F u k a) i) :=
      longCodeLowDegreeInfluence_cloud_le_avg (q := q) (R := R) (D := D) G F u a L i
    _ =
    Probability.avg (fun k : Fin D =>
      longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeFiber (F (G.edgeVertex u k)) a)
        ((G.edgePerm u k) i)) := by
          unfold longCodeCloudPermutedFiber
          apply avg_congr
          intro k
          simpa using
            longCodeLowDegreeInfluence_permute
              (q := q) (R := R) (G.edgePerm u k) L
              (longCodeFiber (F (G.edgeVertex u k)) a) i

end

end
end UniqueGames
