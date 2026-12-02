import PCP.Dinur.Cheeger.OneSided

/-!
# The converse Cheeger bound at an eigenvector

This module combines the threshold grid (`PCP.Dinur.Cheeger.Grid`), the one-sided truncation
lemmas (`PCP.Dinur.Cheeger.OneSided`) and the general-vector sweep
(`edgeExpansion_sq_le_of_general_sweep`) into the converse Cheeger bound at an eigenvector:

  `h(G)² ≤ 2D·(D − λ_i)`   (for the `i`-th eigenvector of a `D`-regular graph),

under the hypothesis that `τ` is a **median threshold** of `v_i` (both strict sides have `≤ n/2`
vertices); `exists_median` in `PCP.Dinur.Cheeger.Median` supplies one.

The argument: the two truncations `y₊ = (v_i − τ)₊`, `y₋ = (τ − v_i)₊` have half-Dirichlet
energies summing to at most that of `v_i`, which is `D − λ_i` (the per-edge split of
`|v_a − v_b|` into its positive and negative parts), and squared norms summing to
`∑ (v_i − τ)² ≥ ‖v_i‖² = 1` (since `v_i ⟂ 𝟙`, `∑ v_i = 0`). The mediant inequality picks a side
whose Rayleigh quotient is `≤ D − λ_i`; both sides are admissible by the median property.
Feeding that side to the general sweep gives the bound.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators RealInnerProductSpace
open Matrix Finset

variable {V S : Type*} [Fintype V] [DecidableEq V]

/-- The `i`-th eigenvector of `G` as a coordinate function `V → ℝ`. -/
noncomputable def eigVec (G : ConstraintGraph V S) (i : V) : V → ℝ :=
  fun x => (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V) x

/-- The inner product of the all-ones indicator with any vector is its coordinate
sum: `⟪𝟙_univ, y⟫ = ∑ x, y x`. -/
theorem inner_indicatorVec_univ_eq_sum (y : EuclideanSpace ℝ V) :
    ⟪indicatorVec (Finset.univ : Finset V), y⟫ = ∑ x, y x := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [indicatorVec_apply]
  simp [Finset.mem_univ]

/-- The "all-ones inner product" of the eigenvector is its coordinate sum:
`⟪𝟙, v_i⟫ = ∑ x, v_i x`. -/
theorem sum_eigVec_eq_inner_indicator (G : ConstraintGraph V S) (i : V) :
    (∑ x, eigVec G i x) =
      ⟪indicatorVec (Finset.univ : Finset V),
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)⟫ := by
  rw [inner_indicatorVec_univ_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [eigVec]

/-- **Centeredness of a non-top eigenvector.**  If `i₀` carries the all-ones top
eigenvector (`htop`) and `i ≠ i₀`, then `∑ x, v_i x = 0`: the `i`-th eigenvector is
orthogonal to the all-ones vector (orthonormality of the eigenbasis), so its
coordinate sum vanishes. -/
theorem sum_eigVec_eq_zero (G : ConstraintGraph V S) (i₀ : V) (hV : 0 < Fintype.card V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) :
    (∑ x, eigVec G i x) = 0 := by
  rw [sum_eigVec_eq_inner_indicator]
  -- ⟪𝟙, v_i⟫ = √n · ⟪v_{i₀}, v_i⟫ via htop; and ⟪v_{i₀}, v_i⟫ = 0 by orthonormality.
  have hsn : (0 : ℝ) < Real.sqrt (Fintype.card V) := by
    apply Real.sqrt_pos.mpr; exact_mod_cast hV
  have hortho : ⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ :
        EuclideanSpace ℝ V),
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i :
        EuclideanSpace ℝ V)⟫ = 0 :=
    G.isHermitian_adjCountMatrix.eigenvectorBasis.orthonormal.2 (Ne.symm hi)
  rw [htop] at hortho
  rw [inner_smul_left] at hortho
  simp only [RCLike.conj_to_real, map_inv₀] at hortho
  have : (Real.sqrt (Fintype.card V))⁻¹ *
      ⟪indicatorVec (Finset.univ : Finset V),
        (G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)⟫ = 0 := by
    convert hortho using 2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (by positivity)
  · exact h

omit [DecidableEq V] in
/-- **The shifted mass identity.**  For a centered function (`∑ v = 0`),
`∑ x, (v x − τ)² = (∑ x, (v x)²) + τ²·n`.  The cross term `−2τ∑v` vanishes by
centeredness. -/
theorem sum_sub_sq_eq_of_centered (v : V → ℝ) (τ : ℝ) (hc : (∑ x, v x) = 0) :
    (∑ x, (v x - τ) ^ 2) = (∑ x, (v x) ^ 2) + τ ^ 2 * (Fintype.card V) := by
  have hexp : ∀ x, (v x - τ) ^ 2 = (v x) ^ 2 - 2 * τ * v x + τ ^ 2 := by
    intro x; ring
  rw [Finset.sum_congr rfl (fun x _ => hexp x)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hc, mul_zero, sub_zero]
  rw [Finset.sum_const, Finset.card_univ]
  simp [mul_comm]

omit [DecidableEq V] in
/-- **The two-sided mass lower bound `≥ ∑ v²`.**  For a centered `v`, the total
truncation mass `∑ y₊² + ∑ y₋² = ∑ (v − τ)²` is at least `∑ v²`.  (The shift only
adds `τ²n ≥ 0`.) -/
theorem sum_truncPos_truncNeg_sq_ge_of_centered (v : V → ℝ) (τ : ℝ)
    (hc : (∑ x, v x) = 0) :
    (∑ x, (v x) ^ 2) ≤
      (∑ x, (truncPos v τ x) ^ 2) + (∑ x, (truncNeg v τ x) ^ 2) := by
  rw [sum_truncPos_truncNeg_sq_add]
  rw [sum_sub_sq_eq_of_centered v τ hc]
  have : (0 : ℝ) ≤ τ ^ 2 * (Fintype.card V) := by positivity
  linarith

/-! ### The truncated eigenvectors as Euclidean-space vectors -/

/-- The upper truncation `(v_i − τ)₊` of the `i`-th eigenvector, as a Euclidean
vector. -/
noncomputable def truncPosVec (G : ConstraintGraph V S) (i : V) (τ : ℝ) :
    EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm (truncPos (eigVec G i) τ)

/-- The lower truncation `(τ − v_i)₊` of the `i`-th eigenvector, as a Euclidean
vector. -/
noncomputable def truncNegVec (G : ConstraintGraph V S) (i : V) (τ : ℝ) :
    EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm (truncNeg (eigVec G i) τ)

@[simp]
theorem truncPosVec_apply (G : ConstraintGraph V S) (i : V) (τ : ℝ) (x : V) :
    truncPosVec G i τ x = truncPos (eigVec G i) τ x := rfl

@[simp]
theorem truncNegVec_apply (G : ConstraintGraph V S) (i : V) (τ : ℝ) (x : V) :
    truncNegVec G i τ x = truncNeg (eigVec G i) τ x := rfl

/-- The upper truncation vector has the same squared level cuts as its coordinate
function. -/
theorem levelCut_truncPosVec_sq
    (G : ConstraintGraph V S) (i : V) (τ t : ℝ) :
    levelCut (fun v => (truncPosVec G i τ v) ^ 2) t =
      levelCut (fun v => (truncPos (eigVec G i) τ v) ^ 2) t := by
  ext v
  simp [levelCut]

/-- The lower truncation vector has the same squared level cuts as its coordinate
function. -/
theorem levelCut_truncNegVec_sq
    (G : ConstraintGraph V S) (i : V) (τ t : ℝ) :
    levelCut (fun v => (truncNegVec G i τ v) ^ 2) t =
      levelCut (fun v => (truncNeg (eigVec G i) τ v) ^ 2) t := by
  ext v
  simp [levelCut]

/-- The squared norm of the upper truncated vector is the mass sum. -/
theorem normSq_truncPosVec (G : ConstraintGraph V S) (i : V) (τ : ℝ) :
    ‖truncPosVec G i τ‖ ^ 2 = ∑ x, (truncPos (eigVec G i) τ x) ^ 2 := by
  rw [normSq_eq_sum_sq]
  apply Finset.sum_congr rfl; intro x _; rw [truncPosVec_apply]

/-- The squared norm of the lower truncated vector is the mass sum. -/
theorem normSq_truncNegVec (G : ConstraintGraph V S) (i : V) (τ : ℝ) :
    ‖truncNegVec G i τ‖ ^ 2 = ∑ x, (truncNeg (eigVec G i) τ x) ^ 2 := by
  rw [normSq_eq_sum_sq]
  apply Finset.sum_congr rfl; intro x _; rw [truncNegVec_apply]

/-! ### The Dirichlet energy split for the truncated eigenvectors -/

/-- The half-Dirichlet energy `D‖x‖² − ⟪x, A x⟫` equals half the adjacency-weighted
Dirichlet sum.  Restatement of `sum_prod_dirichlet`. -/
theorem halfDirichlet_eq {G : ConstraintGraph V S} {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (x : EuclideanSpace ℝ V) :
    (D : ℝ) * ‖x‖ ^ 2 - ⟪x, Matrix.toEuclideanLin G.adjCountMatrix x⟫ =
      (1 / 2) * ∑ p : V × V, (G.adjCount p.1 p.2 : ℝ) * (x p.1 - x p.2) ^ 2 := by
  rw [sum_prod_dirichlet hreg x]; ring

/-- **The half-Dirichlet energy split for the truncations.**  The half-Dirichlet
energies of the two truncations add up to at most that of the eigenvector:

  `(D‖y₊‖² − ⟪y₊,Ay₊⟫) + (D‖y₋‖² − ⟪y₋,Ay₋⟫) ≤ (D‖v_i‖² − ⟪v_i,Av_i⟫)`.

Converts each half-Dirichlet energy to its adjacency Dirichlet sum
(`halfDirichlet_eq`), then applies the two-sided per-edge non-increase
(`sum_weighted_truncPos_truncNeg_dirichlet_le`). -/
theorem halfDirichlet_truncations_le {G : ConstraintGraph V S} {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (i : V) (τ : ℝ) :
    ((D : ℝ) * ‖truncPosVec G i τ‖ ^ 2 -
        ⟪truncPosVec G i τ, Matrix.toEuclideanLin G.adjCountMatrix (truncPosVec G i τ)⟫) +
      ((D : ℝ) * ‖truncNegVec G i τ‖ ^ 2 -
        ⟪truncNegVec G i τ, Matrix.toEuclideanLin G.adjCountMatrix (truncNegVec G i τ)⟫) ≤
      (D : ℝ) * ‖(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V)‖ ^ 2 -
        ⟪(G.isHermitian_adjCountMatrix.eigenvectorBasis i : EuclideanSpace ℝ V),
          Matrix.toEuclideanLin G.adjCountMatrix
            (G.isHermitian_adjCountMatrix.eigenvectorBasis i)⟫ := by
  rw [halfDirichlet_eq hreg, halfDirichlet_eq hreg, halfDirichlet_eq hreg]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1 / 2)
  -- the eigenvector's Dirichlet sum has the `eigVec` coordinates
  have hbridge :=
    sum_weighted_truncPos_truncNeg_dirichlet_le
      (fun p : V × V => (G.adjCount p.1 p.2 : ℝ)) (fun p => by positivity)
      (eigVec G i) τ
  simpa [eigVec] using hbridge

/-! ### Selecting the Rayleigh-good truncation -/

/-- **Mediant/degenerate selection of the Rayleigh-good side.**  Given nonnegative
numerators `np, nm`, nonnegative denominators `dp, dm` with `np + nm ≤ gap` and
`0 < D₀ ≤ dp + dm` and `0 ≤ gap`, at least one side `(np, dp)` or `(nm, dm)` has a
positive denominator and `n/d ≤ gap/D₀`.  Handles the degenerate case where a
denominator vanishes (then the other carries all the positive mass). -/
theorem exists_rayleigh_good_side {np nm dp dm gap D₀ : ℝ}
    (hnp : 0 ≤ np) (hnm : 0 ≤ nm) (hdp : 0 ≤ dp) (hdm : 0 ≤ dm)
    (hsum : np + nm ≤ gap) (hgap : 0 ≤ gap) (hD₀ : 0 < D₀) (hDle : D₀ ≤ dp + dm) :
    (0 < dp ∧ np / dp ≤ gap / D₀) ∨ (0 < dm ∧ nm / dm ≤ gap / D₀) := by
  have _ : 0 ≤ gap := hgap
  rcases lt_or_eq_of_le hdp with hdp' | hdp0
  · rcases lt_or_eq_of_le hdm with hdm' | hdm0
    · -- both positive: mediant selection
      rcases exists_ratio_le_mediant hnp hnm hdp' hdm' hsum hD₀ hDle with h | h
      · exact Or.inl ⟨hdp', h⟩
      · exact Or.inr ⟨hdm', h⟩
    · -- dm = 0, so all denominator mass is in dp; dp ≥ D₀ > 0
      have hdmz : dm = 0 := hdm0.symm
      have hdppos : 0 < dp := by rw [hdmz] at hDle; linarith
      refine Or.inl ⟨hdppos, ?_⟩
      rw [div_le_div_iff₀ hdppos hD₀]
      -- np·D₀ ≤ gap·dp : since np ≤ gap and D₀ ≤ dp
      nlinarith [hsum, hnm, hDle, hdmz, hgap, hnp, hD₀]
  · -- dp = 0
    have hdpz : dp = 0 := hdp0.symm
    have hdmpos : 0 < dm := by rw [hdpz] at hDle; linarith
    refine Or.inr ⟨hdmpos, ?_⟩
    rw [div_le_div_iff₀ hdmpos hD₀]
    nlinarith [hsum, hnp, hDle, hdpz, hgap, hnm, hD₀]

/-! ### The sweep from a good truncated vector

A form of `edgeExpansion_sq_le_of_general_sweep` that supplies the
grid of `y²` (the grid of a nonnegative function, `grid_of_nonneg`). -/

/-- **The sweep at a good vector.**  For a `D`-regular graph (`0 < D`) and *any*
nonnegative-square vector `y` with `‖y‖² > 0`, supplied with
* admissibility of every nonempty level cut of `y²` (`hadm`), and
* the Rayleigh bound `D‖y‖² − ⟪y,Ay⟫ ≤ gap·‖y‖²` (`hray`, `0 ≤ gap`),

we get `h(G)² ≤ 2D·gap`.  The strictly-monotone nonnegative grid of `y²` is built by
`grid_of_nonneg`; the rest is `edgeExpansion_sq_le_of_general_sweep`. -/
theorem edgeExpansion_sq_le_of_good_vector {G : ConstraintGraph V S} {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (hD : 0 < D)
    (y : EuclideanSpace ℝ V) (hy : 0 < ‖y‖ ^ 2) (gap : ℝ) (hgap : 0 ≤ gap)
    (hadm : ∀ k ∈ Finset.range (gridCard (fun v => (y v) ^ 2)),
      0 < (levelCut (fun v => (y v) ^ 2)
            (gridFun (fun v => (y v) ^ 2) k)).card →
        2 * (levelCut (fun v => (y v) ^ 2)
            (gridFun (fun v => (y v) ^ 2) k)).card ≤ Fintype.card V)
    (hray : (D : ℝ) * ‖y‖ ^ 2 -
        ⟪y, Matrix.toEuclideanLin G.adjCountMatrix y⟫ ≤ gap * ‖y‖ ^ 2) :
    G.edgeExpansion ^ 2 ≤ 2 * (D : ℝ) * gap := by
  set g : V → ℝ := fun v => (y v) ^ 2 with hg
  have hgnonneg : ∀ v, 0 ≤ g v := fun v => by positivity
  obtain ⟨hmono, ht0, hidx, hle⟩ := grid_of_nonneg g hgnonneg
  exact edgeExpansion_sq_le_of_general_sweep hreg hD y hy gap hgap
    (gridFun g) hmono ht0 (gridCard g) (gridIdx g) hidx hle hadm hray

/-! ### The main eigenvector sweep, conditional on a median threshold -/

/-- **The eigenvector converse-Cheeger bound, conditional on a median threshold.**

For a `D`-regular graph (`0 < D`) on `≥ 2` vertices, an all-ones top index `i₀`
(`htop`) and a non-top index `i ≠ i₀` with `λ_i ≤ D` (`hgap`), suppose `τ` is a
**median** of `v_i`: both strict sides have at most half the vertices
(`hmedhi : 2|{τ < v_i}| ≤ n`, `hmedlo : 2|{v_i < τ}| ≤ n`).  Then

  `h(G)² ≤ 2D·(D − λ_i)`.

The two truncations `y₊, y₋` of `v_i` have half-Dirichlet energies summing to
`≤ D − λ_i` (`halfDirichlet_truncations_le`, using `‖v_i‖²=1`, `⟪v_i,Av_i⟫=λ_i`) and
squared norms summing to `≥ 1` (`sum_truncPos_truncNeg_sq_ge_of_centered`, using
`∑ v_i = 0`).  The mediant selection (`exists_rayleigh_good_side`) picks a side with
Rayleigh quotient `≤ D − λ_i` and positive norm; that side is admissible by the
median, so `edgeExpansion_sq_le_of_good_vector` gives the bound. -/
theorem edgeExpansion_sq_le_eigenvector_of_median {G : ConstraintGraph V S} {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (hD : 0 < D) (hV2 : 2 ≤ Fintype.card V)
    (i₀ : V)
    (htop :
      (G.isHermitian_adjCountMatrix.eigenvectorBasis i₀ : EuclideanSpace ℝ V)
        = (Real.sqrt (Fintype.card V))⁻¹ • indicatorVec (Finset.univ : Finset V))
    (i : V) (hi : i ≠ i₀) (hgap : G.eigenvalues i ≤ (D : ℝ)) (τ : ℝ)
    (hmedhi : 2 * ((Finset.univ : Finset V).filter (fun x => τ < eigVec G i x)).card ≤
      Fintype.card V)
    (hmedlo : 2 * ((Finset.univ : Finset V).filter (fun x => eigVec G i x < τ)).card ≤
      Fintype.card V) :
    G.edgeExpansion ^ 2 ≤ 2 * (D : ℝ) * ((D : ℝ) - G.eigenvalues i) := by
  have hV : 0 < Fintype.card V := by omega
  set vvec : EuclideanSpace ℝ V :=
    G.isHermitian_adjCountMatrix.eigenvectorBasis i with hvvec
  have hvnorm : ‖vvec‖ ^ 2 = 1 := normSq_eigenvectorBasis G i
  have hvray : ⟪vvec, Matrix.toEuclideanLin G.adjCountMatrix vvec⟫ = G.eigenvalues i :=
    quadForm_eigenvectorBasis G i
  have hcentered : (∑ x, eigVec G i x) = 0 :=
    sum_eigVec_eq_zero G i₀ hV htop i hi
  set gap : ℝ := (D : ℝ) - G.eigenvalues i with hgapdef
  have hgapnn : 0 ≤ gap := by rw [hgapdef]; linarith
  -- numerators / denominators of the two sides
  set yp := truncPosVec G i τ with hyp
  set ym := truncNegVec G i τ with hym
  set np : ℝ := (D : ℝ) * ‖yp‖ ^ 2 -
    ⟪yp, Matrix.toEuclideanLin G.adjCountMatrix yp⟫ with hnp
  set nm : ℝ := (D : ℝ) * ‖ym‖ ^ 2 -
    ⟪ym, Matrix.toEuclideanLin G.adjCountMatrix ym⟫ with hnm
  set dp : ℝ := ‖yp‖ ^ 2 with hdp
  set dm : ℝ := ‖ym‖ ^ 2 with hdm
  -- nonnegativity of numerators (the half-Dirichlet energy is ≥ 0)
  have hnp_nn : 0 ≤ np := by
    rw [hnp]; have := quadForm_adjCountMatrix_le_degree hreg yp; linarith
  have hnm_nn : 0 ≤ nm := by
    rw [hnm]; have := quadForm_adjCountMatrix_le_degree hreg ym; linarith
  have hdp_nn : 0 ≤ dp := by rw [hdp]; positivity
  have hdm_nn : 0 ≤ dm := by rw [hdm]; positivity
  -- np + nm ≤ gap
  have hsum : np + nm ≤ gap := by
    have h := halfDirichlet_truncations_le hreg i τ
    rw [← hyp, ← hym] at h
    rw [hnp, hnm, hgapdef]
    rw [hvvec] at hvnorm hvray
    rw [hvnorm, hvray] at h
    linarith [h]
  -- 1 ≤ dp + dm
  have hden : (1 : ℝ) ≤ dp + dm := by
    have hmass := sum_truncPos_truncNeg_sq_ge_of_centered (eigVec G i) τ hcentered
    rw [hdp, hdm, normSq_truncPosVec, normSq_truncNegVec]
    have hvsum : (∑ x, (eigVec G i x) ^ 2) = 1 := by
      rw [hvnorm.symm]; rw [normSq_eq_sum_sq]
      apply Finset.sum_congr rfl; intro x _; rw [eigVec, hvvec]
    linarith [hmass, hvsum]
  -- select the Rayleigh-good side
  rcases exists_rayleigh_good_side hnp_nn hnm_nn hdp_nn hdm_nn hsum hgapnn
    (by norm_num : (0:ℝ) < 1) (by linarith [hden]) with
    ⟨hdppos, hratio⟩ | ⟨hdmpos, hratio⟩
  · -- upper side y₊
    rw [div_one] at hratio
    have hray : (D : ℝ) * ‖yp‖ ^ 2 -
        ⟪yp, Matrix.toEuclideanLin G.adjCountMatrix yp⟫ ≤ gap * ‖yp‖ ^ 2 := by
      have := (div_le_iff₀ hdppos).mp hratio
      rw [hnp, hdp] at this; linarith [this]
    have hypos : 0 < ‖yp‖ ^ 2 := by rw [← hdp]; exact hdppos
    have hadm : ∀ k ∈ Finset.range (gridCard (fun v => (yp v) ^ 2)),
        0 < (levelCut (fun v => (yp v) ^ 2)
              (gridFun (fun v => (yp v) ^ 2) k)).card →
          2 * (levelCut (fun v => (yp v) ^ 2)
              (gridFun (fun v => (yp v) ^ 2) k)).card ≤ Fintype.card V := by
      intro k _ _
      have ht0 : 0 ≤ gridFun (fun v => (yp v) ^ 2) k :=
        gridFun_nonneg _ (fun v => by positivity) k
      have := levelCut_truncPos_admissible (eigVec G i) τ hmedhi ht0
      simpa [hyp] using this
    have hconcl := edgeExpansion_sq_le_of_good_vector hreg hD yp hypos gap hgapnn hadm hray
    rw [hgapdef] at hconcl; exact hconcl
  · -- lower side y₋
    rw [div_one] at hratio
    have hray : (D : ℝ) * ‖ym‖ ^ 2 -
        ⟪ym, Matrix.toEuclideanLin G.adjCountMatrix ym⟫ ≤ gap * ‖ym‖ ^ 2 := by
      have := (div_le_iff₀ hdmpos).mp hratio
      rw [hnm, hdm] at this; linarith [this]
    have hypos : 0 < ‖ym‖ ^ 2 := by rw [← hdm]; exact hdmpos
    have hadm : ∀ k ∈ Finset.range (gridCard (fun v => (ym v) ^ 2)),
        0 < (levelCut (fun v => (ym v) ^ 2)
              (gridFun (fun v => (ym v) ^ 2) k)).card →
          2 * (levelCut (fun v => (ym v) ^ 2)
              (gridFun (fun v => (ym v) ^ 2) k)).card ≤ Fintype.card V := by
      intro k _ _
      have ht0 : 0 ≤ gridFun (fun v => (ym v) ^ 2) k :=
        gridFun_nonneg _ (fun v => by positivity) k
      have := levelCut_truncNeg_admissible (eigVec G i) τ hmedlo ht0
      simpa [hym] using this
    have hconcl := edgeExpansion_sq_le_of_good_vector hreg hD ym hypos gap hgapnn hadm hray
    rw [hgapdef] at hconcl; exact hconcl

end ConstraintGraph
end
end PCP.Dinur
