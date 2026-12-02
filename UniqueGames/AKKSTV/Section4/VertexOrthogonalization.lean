import UniqueGames.AKKSTV.Section4.OrthogonalizingCorrection
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The disjoint-vertex correction in AKKSTV Lemma 4.2

Each vertex gets its own block of correction coordinates (`orthogonalizingCorrection`).  The
Hilbert direct sum of the original vectors with these blocks has unit total norm and orthogonal
labels at each vertex, and leaves every inner product between distinct vertices unchanged
(`orthogonalizedVectors_properties`).  This is the first step of the proof of Lemma 4.2 in
Appendix A.2 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV).
-/

namespace UniqueGames.AKKSTV

open scoped BigOperators InnerProductSpace

noncomputable section

variable {V Lab H : Type*} [Fintype V] [DecidableEq V]
  [Fintype Lab] [DecidableEq Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The correction vector of label `i` at vertex `u`: the coordinates
`orthogonalizingCorrection (b u) s i` (with slack `s = 1 − ∑ₐ ∑_c |⟪b u a, b u c⟫|`) placed in
the block of `u`, and `0` in the blocks of other vertices. -/
def vertexCorrection (b : V → Lab → H) (u : V) (i : Lab) :
    EuclideanSpace ℝ (V × (Lab × Lab)) :=
  WithLp.toLp 2 (fun p => if p.1 = u then
    orthogonalizingCorrection (b u) (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) i p.2
    else 0)

/-- The original vector together with its correction vector, in the Hilbert direct sum
`WithLp 2 (H × _)` (not the sup-norm product). -/
def orthogonalizedVectors (b : V → Lab → H) (u : V) (i : Lab) :
    WithLp 2 (H × EuclideanSpace ℝ (V × (Lab × Lab))) :=
  WithLp.toLp 2 (b u i, vertexCorrection b u i)

/-- The Gram entries of `orthogonalizedVectors`: the original entry, plus the inner product of
the correction vectors when `u = v`; the correction blocks of distinct vertices are
orthogonal. -/
theorem orthogonalizedVectors_inner (b : V → Lab → H) (u v : V) (i j : Lab) :
    ⟪orthogonalizedVectors b u i, orthogonalizedVectors b v j⟫_ℝ =
      ⟪b u i,b v j⟫_ℝ +
        if u = v then
          ip (orthogonalizingCorrection (b u) (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) i)
            (orthogonalizingCorrection (b u) (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) j)
        else 0 := by
  simp only [orthogonalizedVectors, WithLp.prod_inner_apply]
  congr 1
  simp only [vertexCorrection, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type]
  by_cases huv : u = v
  · subst v
    simp only [↓reduceIte]
    have hrow (w : V) :
        (∑ p : Lab × Lab,
          (if w = u then orthogonalizingCorrection (b u)
            (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) j p else 0) *
          (if w = u then orthogonalizingCorrection (b u)
            (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) i p else 0)) =
        if w = u then
          ip (orthogonalizingCorrection (b u) (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) i)
            (orthogonalizingCorrection (b u) (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) j)
        else 0 := by
      by_cases hw : w = u
      · simp only [hw, ↓reduceIte, ip]
        apply Finset.sum_congr rfl
        intro p _
        ring
      · simp [hw]
    simp only [Fintype.sum_prod_type] at hrow
    simp only [hrow]
    simp
  · simp only [huv, ↓reduceIte]
    have hzero (w : V) (p : Lab × Lab) :
        (if w = v then orthogonalizingCorrection (b v)
          (1 - ∑ a : Lab, ∑ c : Lab, |⟪b v a,b v c⟫_ℝ|) j p else 0) *
        (if w = u then orthogonalizingCorrection (b u)
          (1 - ∑ a : Lab, ∑ c : Lab, |⟪b u a,b u c⟫_ℝ|) i p else 0) = 0 := by
      by_cases hw : w = u
      · subst w
        simp [huv]
      · simp [hw]
    simp only [hzero, Finset.sum_const_zero]

/-- The first step of Appendix A.2: under the local Gram bound, the corrected vectors have unit
total norm and orthogonal labels at every vertex, and the same inner products as `b` between
distinct vertices.  Nonnegativity of Gram entries comes only after the tensor-square step. -/
theorem orthogonalizedVectors_properties [Nonempty Lab] (b : V → Lab → H)
    (hbudget : ∀ u, (∑ i : Lab, ∑ j : Lab, |⟪b u i,b u j⟫_ℝ|) ≤ 1) :
    (∀ u, ∑ i : Lab, ‖orthogonalizedVectors b u i‖ ^ 2 = 1) ∧
    (∀ u i j, i ≠ j → ⟪orthogonalizedVectors b u i, orthogonalizedVectors b u j⟫_ℝ = 0) ∧
    (∀ u v, u ≠ v → ∀ i j,
      ⟪orthogonalizedVectors b u i, orthogonalizedVectors b v j⟫_ℝ = ⟪b u i,b v j⟫_ℝ) := by
  constructor
  · intro u
    simp only [← real_inner_self_eq_norm_sq, orthogonalizedVectors_inner, ↓reduceIte]
    simp only [real_inner_self_eq_norm_sq]
    exact orthogonalizingCorrection_unit (b u) (hbudget u)
  · constructor
    · intro u i j hij
      rw [orthogonalizedVectors_inner]
      simp only [↓reduceIte, orthogonalizingCorrection_offDiagonal (b u) _ i j hij]
      ring
    · intro u v huv i j
      rw [orthogonalizedVectors_inner]
      simp [huv]

end
end UniqueGames.AKKSTV
