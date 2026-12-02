import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Slice.FKN.Spectrum.TranspositionDirichlet

/-!
# Projection onto centered coordinate indicators

Projecting a mean-zero function onto the centered coordinate indicators
gives a degree-one eigenfunction. The orthogonal remainder has zero sum
on every one-coordinate fiber.
-/

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace Slice.FKN

variable {n c : ℕ} {κ : Fin c → ℕ}

/-- The indicator of a color at a given coordinate, minus its mean. -/
def centeredCoordIndicator (κ : Fin c → ℕ) (j : Fin n) (i : Fin c) :
    Multislice n c κ → ℝ :=
  fun u => coordIndicator j i u - (κ i : ℝ) / (n : ℝ)

theorem avg_centeredCoordIndicator (hsum : ∑ i, κ i = n) (j : Fin n) (i : Fin c) :
    Probability.avg (centeredCoordIndicator κ j i) = 0 := by
  have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  unfold centeredCoordIndicator
  rw [Probability.avg_sub, avg_coordIndicator hsum, Probability.avg_const,
    sub_self]

theorem transpositionAverage_centeredCoordIndicator (hn : 2 ≤ n) (j : Fin n) (i : Fin c) :
    transpositionAverage (centeredCoordIndicator κ j i) =
      fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * centeredCoordIndicator κ j i u := by
  change transpositionAverage (fun u => coordIndicator j i u +
    (fun _ : Multislice n c κ => -((κ i : ℝ) / (n : ℝ))) u) = _
  rw [transpositionAverage_add κ hn, transpositionAverage_const κ hn,
    transpositionAverage_coordIndicator κ hn]
  funext u
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [centeredCoordIndicator]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
  ring

theorem sum_mul_coordIndicator_eq_sum_fiber (f : Multislice (n + 1) c κ → ℝ)
    (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}) :
    (∑ u, f u * coordIndicator p i.val u) =
      ∑ u, f (coordFiberEquiv p i.val i.property u).val := by
  classical
  rw [← sum_splitCoordinate p (fun u => f u * coordIndicator p i.val u)]
  have h (j : {i : Fin c // 0 < κ i}) :
      (∑ u, f (coordFiberEquiv p j.val j.property u).val *
        coordIndicator p i.val (coordFiberEquiv p j.val j.property u).val) =
      if j = i then ∑ u, f (coordFiberEquiv p j.val j.property u).val else 0 := by
    by_cases hji : j = i
    · subst j
      simp [coordIndicator]
    · have hne : j.val ≠ i.val := fun heq => hji (Subtype.ext heq)
      simp [coordIndicator, hji, hne]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The span in the Euclidean space of functions with counting measure. -/
def centeredCoordinateSpan (κ : Fin c → ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Multislice n c κ)) :=
  Submodule.span ℝ (Set.range (fun p : Fin n × Fin c =>
    WithLp.toLp 2 (centeredCoordIndicator κ p.1 p.2)))

theorem mem_centeredCoordinateSpan_properties (hn : 2 ≤ n) (hsum : ∑ i, κ i = n)
    {v : EuclideanSpace ℝ (Multislice n c κ)} (hv : v ∈ centeredCoordinateSpan (n := n) κ) :
    IsDegreeOne (WithLp.ofLp v) ∧ (∑ u, WithLp.ofLp v u) = 0 ∧
      transpositionAverage (WithLp.ofLp v) =
        fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * WithLp.ofLp v u := by
  unfold centeredCoordinateSpan at hv
  refine Submodule.span_induction (p := fun v _ => IsDegreeOne (WithLp.ofLp v) ∧
    (∑ u, WithLp.ofLp v u) = 0 ∧ transpositionAverage (WithLp.ofLp v) =
      fun u => ((n : ℝ) - 3) / ((n : ℝ) - 1) * WithLp.ofLp v u) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨⟨j, i⟩, rfl⟩
    refine ⟨?_, ?_, transpositionAverage_centeredCoordIndicator hn j i⟩
    · change IsPolyDegreeOne (centeredCoordIndicator κ j i)
      unfold centeredCoordIndicator
      simpa only [sub_eq_add_neg] using
        (isPolyDegreeOne_coordIndicator (κ := κ) j i).add
          (isPolyDegreeOne_const (-((κ i : ℝ) / (n : ℝ))))
    · have : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
      have hcard : (Fintype.card (Multislice n c κ) : ℝ) ≠ 0 := by positivity
      exact (div_eq_zero_iff.1 (avg_centeredCoordIndicator hsum j i)).resolve_right hcard
  · refine ⟨isPolyDegreeOne_const (κ := κ) 0, by simp, ?_⟩
    change transpositionAverage (fun _ : Multislice n c κ => 0) =
      (fun _ => ((n : ℝ) - 3) / ((n : ℝ) - 1) * 0)
    simpa using transpositionAverage_const κ hn 0
  · intro x y _ _ ⟨hx, hxsum, hxe⟩ ⟨hy, hysum, hye⟩
    refine ⟨hx.add hy, ?_, ?_⟩
    · simp only [WithLp.ofLp_add, Pi.add_apply, Finset.sum_add_distrib, hxsum, hysum, add_zero]
    · rw [WithLp.ofLp_add]
      change transpositionAverage (fun u => WithLp.ofLp x u + WithLp.ofLp y u) = _
      rw [transpositionAverage_add κ hn (WithLp.ofLp x) (WithLp.ofLp y), hxe, hye]
      funext u
      exact (mul_add _ _ _).symm
  · intro a x _ ⟨hx, hxsum, hxe⟩
    refine ⟨hx.smul a, ?_, ?_⟩
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hxsum, mul_zero]
    · rw [WithLp.ofLp_smul]
      change transpositionAverage (fun u => a * WithLp.ofLp x u) = _
      rw [transpositionAverage_smul κ hn a (WithLp.ofLp x), hxe]
      funext u
      exact mul_left_comm _ _ _

theorem exists_coordinateProjection (hn : 2 ≤ n + 1) (hsum : ∑ i, κ i = n + 1)
    (f : Multislice (n + 1) c κ → ℝ) (hf : ∑ u, f u = 0) :
    ∃ g : Multislice (n + 1) c κ → ℝ, IsDegreeOne g ∧
      transpositionAverage g = (fun u => ((↑(n + 1 : ℕ) : ℝ) - 3) /
        ((↑(n + 1 : ℕ) : ℝ) - 1) * g u) ∧
      (∑ u, g u * (f u - g u)) = 0 ∧
      ∀ (p : Fin (n + 1)) (i : {i : Fin c // 0 < κ i}),
        ∑ u, (f - g) (coordFiberEquiv p i.val i.property u).val = 0 := by
  let S := centeredCoordinateSpan (n := n + 1) κ
  let v := WithLp.toLp 2 f
  let g := WithLp.ofLp (S.starProjection v)
  have hg : S.starProjection v ∈ S := (S.orthogonalProjectionOnto v).property
  obtain ⟨hdegree, hgsum, heig⟩ := mem_centeredCoordinateSpan_properties hn hsum hg
  have hrem := S.sub_starProjection_mem_orthogonal v
  rw [Submodule.mem_orthogonal'] at hrem
  have horth (a : Multislice (n + 1) c κ → ℝ) (ha : WithLp.toLp 2 a ∈ S) :
      ∑ u, a u * (f u - g u) = 0 := by
    have h := hrem _ ha
    rw [PiLp.inner_apply] at h
    simpa [g, v, WithLp.ofLp_sub, mul_comm] using h
  refine ⟨g, hdegree, heig, horth g hg, ?_⟩
  intro p i
  rw [← sum_mul_coordIndicator_eq_sum_fiber]
  have hindicator := horth (centeredCoordIndicator κ p i.val)
    (Submodule.subset_span (Set.mem_range_self (p, i.val)))
  have hzero : ∑ u, (f u - g u) = 0 := by
    rw [Finset.sum_sub_distrib, hf, show ∑ u, g u = 0 from hgsum, sub_zero]
  simp only [centeredCoordIndicator, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hzero, mul_zero, sub_zero] at hindicator
  simpa only [Pi.sub_apply, mul_comm] using hindicator

end Slice.FKN
