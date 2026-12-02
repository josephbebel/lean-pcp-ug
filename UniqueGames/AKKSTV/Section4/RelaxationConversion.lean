import UniqueGames.AKKSTV.Basic
import UniqueGames.AKKSTV.Section4.VertexOrthogonalization

/-!
# AKKSTV Lemma 4.2: conversion of vector relaxations

Lemma 4.2 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding
Constraint Graphs are Easy*, with its proof from Appendix A.2.  A vector family satisfying only
the local Gram bound `∑ᵢ ∑ⱼ |⟪b u i, b u j⟫| ≤ 1` is converted into a `VectorLabeling`
(unit total norm, orthogonal labels, nonnegative Gram entries) with at most twice the defect.
The first step is the per-vertex orthogonalizing correction (`orthogonalizedVectors`); the second
is the normalized tensor square `x ↦ (x ⊗ x)/‖x‖`, which preserves norms and orthogonality, makes
all Gram entries nonnegative, and bounds the squared original correlation by the new correlation
(`normalizedTensorSquare_correlation`).  `lemma_4_2` is stated for loopless instances, which
include the symmetrization of a bipartite game.
-/

namespace UniqueGames.AKKSTV

open scoped BigOperators InnerProductSpace

noncomputable section

variable {Φ : Type*} [Fintype Φ]

/-- The normalized tensor square `x ↦ (x ⊗ x) / ‖x‖`, with `0` sent to `0`. -/
def normalizedTensorSquare (x : EuclideanSpace ℝ Φ) : EuclideanSpace ℝ (Φ × Φ) :=
  WithLp.toLp 2 (fun p => x p.1 * x p.2 / ‖x‖)

/-- `⟪x̂, ŷ⟫ = ⟪x, y⟫² / (‖x‖ ‖y‖)` for the normalized tensor squares `x̂, ŷ`. -/
theorem normalizedTensorSquare_inner (x y : EuclideanSpace ℝ Φ) :
    ⟪normalizedTensorSquare x, normalizedTensorSquare y⟫_ℝ =
      ⟪x,y⟫_ℝ ^ 2 / (‖x‖ * ‖y‖) := by
  simp only [normalizedTensorSquare, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fintype.sum_prod_type]
  have hp (a b : Φ) :
      (y a * y b / ‖y‖) * (x a * x b / ‖x‖) =
        (y a * x a) * (y b * x b) / (‖x‖ * ‖y‖) := by ring
  simp only [hp, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The normalized tensor square preserves squared norms, including at zero. -/
theorem normalizedTensorSquare_norm_sq (x : EuclideanSpace ℝ Φ) :
    ‖normalizedTensorSquare x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, normalizedTensorSquare_inner,
    real_inner_self_eq_norm_sq]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · field_simp

/-- Every Gram entry of the normalized tensor square is nonnegative. -/
theorem normalizedTensorSquare_inner_nonneg (x y : EuclideanSpace ℝ Φ) :
    0 ≤ ⟪normalizedTensorSquare x, normalizedTensorSquare y⟫_ℝ := by
  rw [normalizedTensorSquare_inner]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The squared-correlation inequality of Appendix A.2: if `∑ᵢ ‖xᵢ‖² = ∑ᵢ ‖yᵢ‖² = 1`, then
`(∑ᵢ ⟪xᵢ, y_{σ i}⟫)² ≤ ∑ᵢ ⟪x̂ᵢ, ŷ_{σ i}⟫` for every permutation `σ`.  The proof is weighted
Cauchy–Schwarz with weights `‖xᵢ‖ ‖y_{σ i}‖`, whose sum is at most `1`. -/
theorem normalizedTensorSquare_correlation {Lab : Type*} [Fintype Lab]
    (x y : Lab → EuclideanSpace ℝ Φ)
    (hx : ∑ i : Lab, ‖x i‖ ^ 2 = 1) (hy : ∑ i : Lab, ‖y i‖ ^ 2 = 1)
    (σ : Equiv.Perm Lab) :
    (∑ i : Lab, ⟪x i,y (σ i)⟫_ℝ) ^ 2 ≤
      ∑ i : Lab, ⟪normalizedTensorSquare (x i), normalizedTensorSquare (y (σ i))⟫_ℝ := by
  have hyperm : (∑ i : Lab, ‖y (σ i)‖ ^ 2) = 1 := by
    calc
      _ = ∑ i : Lab, ‖y i‖ ^ 2 := Fintype.sum_equiv σ _ _ (fun _ => rfl)
      _ = 1 := hy
  have hweight : (∑ i : Lab, ‖x i‖ * ‖y (σ i)‖) ≤ 1 := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y (σ i)‖)
    rw [hx, hyperm] at h
    norm_num at h
    exact h
  have hpair (i : Lab) :
      ⟪x i,y (σ i)⟫_ℝ ^ 2 =
        (‖x i‖ * ‖y (σ i)‖) *
          ⟪normalizedTensorSquare (x i), normalizedTensorSquare (y (σ i))⟫_ℝ := by
    rw [normalizedTensorSquare_inner]
    by_cases hz : ‖x i‖ * ‖y (σ i)‖ = 0
    · rcases mul_eq_zero.mp hz with hxi | hyi
      · rw [norm_eq_zero.mp hxi]
        simp
      · rw [norm_eq_zero.mp hyi]
        simp
    · rw [mul_div_cancel₀ _ hz]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (norm_nonneg (x i)) (norm_nonneg (y (σ i))))
    (fun i _ => normalizedTensorSquare_inner_nonneg (x i) (y (σ i)))
    (fun i _ => (hpair i).le)
  calc
    _ ≤ (∑ i : Lab, ‖x i‖ * ‖y (σ i)‖) *
        ∑ i : Lab, ⟪normalizedTensorSquare (x i), normalizedTensorSquare (y (σ i))⟫_ℝ := hcs
    _ ≤ 1 * ∑ i : Lab, ⟪normalizedTensorSquare (x i), normalizedTensorSquare (y (σ i))⟫_ℝ :=
      mul_le_mul_of_nonneg_right hweight (Finset.sum_nonneg fun i _ =>
        normalizedTensorSquare_inner_nonneg (x i) (y (σ i)))
    _ = _ := one_mul _

variable {V Lab : Type*} [Fintype V] [Fintype Lab]

/-- The vector labeling obtained by applying the normalized tensor square to a family with unit
total norm and orthogonal labels at every vertex. -/
def tensorSquareLabeling (x : V → Lab → EuclideanSpace ℝ Φ)
    (hunit : ∀ u, ∑ i : Lab, ‖x u i‖ ^ 2 = 1)
    (horth : ∀ u i j, i ≠ j → ⟪x u i,x u j⟫_ℝ = 0) :
    SDP.VectorLabeling V Lab (EuclideanSpace ℝ (Φ × Φ)) where
  vec u i := normalizedTensorSquare (x u i)
  unit u := by
    simp only [normalizedTensorSquare_norm_sq]
    exact hunit u
  orthogonal u i j hij := by
    rw [normalizedTensorSquare_inner, horth u i j hij]
    simp
  nonneg u v i j := normalizedTensorSquare_inner_nonneg (x u i) (x v j)

/-- The defect of `tensorSquareLabeling` is at most twice the weighted defect of the original
family, by the squared-correlation inequality and `1 − c² ≤ 2(1 − c)`. -/
theorem tensorSquareLabeling_defect_le [DecidableEq Lab] (U : UGInstance V Lab)
    (x : V → Lab → EuclideanSpace ℝ Φ)
    (hunit : ∀ u, ∑ i : Lab, ‖x u i‖ ^ 2 = 1)
    (horth : ∀ u i j, i ≠ j → ⟪x u i,x u j⟫_ℝ = 0) :
    U.sdpDefect (tensorSquareLabeling x hunit horth) ≤
      2 * ∑ e : V × V, (U.edges.p e : ℝ) *
        (1 - ∑ i : Lab, ⟪x e.1 i,x e.2 (U.perm e.1 e.2 i)⟫_ℝ) := by
  unfold UGInstance.sdpDefect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hcorr := normalizedTensorSquare_correlation (x e.1) (x e.2)
    (hunit e.1) (hunit e.2) (U.perm e.1 e.2)
  have hsq := sq_nonneg ((∑ i : Lab, ⟪x e.1 i,x e.2 (U.perm e.1 e.2 i)⟫_ℝ) - 1)
  have hedge : U.edgeDefect (tensorSquareLabeling x hunit horth) e ≤
      2 * (1 - ∑ i : Lab, ⟪x e.1 i,x e.2 (U.perm e.1 e.2 i)⟫_ℝ) := by
    unfold UGInstance.edgeDefect SDP.VectorLabeling.corr
    change 1 - (∑ i : Lab, ⟪normalizedTensorSquare (x e.1 i),
      normalizedTensorSquare (x e.2 (U.perm e.1 e.2 i))⟫_ℝ) ≤ _
    nlinarith only [hcorr, hsq]
  calc
    _ ≤ (U.edges.p e : ℝ) *
        (2 * (1 - ∑ i : Lab, ⟪x e.1 i,x e.2 (U.perm e.1 e.2 i)⟫_ℝ)) :=
      mul_le_mul_of_nonneg_left hedge (by positivity)
    _ = _ := by ring

/-- **Lemma 4.2 of AKKSTV**, for loopless instances: a vector family satisfying the local Gram
bound `∑ᵢ ∑ⱼ |⟪b u i, b u j⟫| ≤ 1` at every vertex yields a `VectorLabeling` whose defect is at
most twice the weighted defect `∑ₑ pₑ (1 − ∑ᵢ ⟪b_{u,i}, b_{v,π_e i}⟫)` of `b`. -/
theorem lemma_4_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [DecidableEq V] [DecidableEq Lab] [Nonempty Lab]
    (U : UGInstance V Lab) (b : V → Lab → H)
    (hbudget : ∀ u, (∑ i : Lab, ∑ j : Lab, |⟪b u i,b u j⟫_ℝ|) ≤ 1)
    (hloopless : ∀ u, U.edges.p (u,u) = 0) :
    ∃ d : ℕ, ∃ L : SDP.VectorLabeling V Lab (EuclideanSpace ℝ (Fin d × Fin d)),
      U.sdpDefect L ≤ 2 * ∑ e : V × V, (U.edges.p e : ℝ) *
        (1 - ∑ i : Lab, ⟪b e.1 i,b e.2 (U.perm e.1 e.2 i)⟫_ℝ) := by
  obtain ⟨hunitB, horthB, hcross⟩ := orthogonalizedVectors_properties b hbudget
  obtain ⟨d, c, hc⟩ := exists_coords (fun p : V × Lab => orthogonalizedVectors b p.1 p.2)
  let x : V → Lab → EuclideanSpace ℝ (Fin d) := fun u i => WithLp.toLp 2 (c (u,i))
  have hgram (u v : V) (i j : Lab) :
      ⟪x u i,x v j⟫_ℝ = ⟪orthogonalizedVectors b u i,orthogonalizedVectors b v j⟫_ℝ := by
    simp only [x, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    convert hc (u,i) (v,j) using 1
    unfold ip
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hunit : ∀ u, ∑ i : Lab, ‖x u i‖ ^ 2 = 1 := by
    intro u
    simp only [← real_inner_self_eq_norm_sq]
    simp only [hgram, real_inner_self_eq_norm_sq]
    exact hunitB u
  have horth : ∀ u i j, i ≠ j → ⟪x u i,x u j⟫_ℝ = 0 := by
    intro u i j hij
    rw [hgram]
    exact horthB u i j hij
  refine ⟨d, tensorSquareLabeling x hunit horth, ?_⟩
  have hdef := tensorSquareLabeling_defect_le U x hunit horth
  have hsource :
      (∑ e : V × V, (U.edges.p e : ℝ) *
        (1 - ∑ i : Lab, ⟪x e.1 i,x e.2 (U.perm e.1 e.2 i)⟫_ℝ)) =
      ∑ e : V × V, (U.edges.p e : ℝ) *
        (1 - ∑ i : Lab, ⟪b e.1 i,b e.2 (U.perm e.1 e.2 i)⟫_ℝ) := by
    apply Finset.sum_congr rfl
    intro ⟨u,v⟩ _
    by_cases huv : u = v
    · subst v
      simp [hloopless]
    · simp only [hgram, hcross u v huv]
  rw [hsource] at hdef
  exact hdef

end
end UniqueGames.AKKSTV
