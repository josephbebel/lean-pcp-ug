import PCP.ALMSS.BestPoly
import PCP.ALMSS.BerlekampWelch
import PCP.ALMSS.PolyMatrixKernel
import Probability.Events.Zero
import PCP.RazSafra.Lemma4.LowDegreeReconstruction
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Arora–Safra bivariate stitching (ALMSS Theorem 69)

If a function `A : F² → F` is close to the best degree-`≤ r` polynomial on most rows and on most
columns, then it is close to a single bivariate polynomial of degree `≤ r` in each variable.
Arora, Lund, Motwani, Sudan and Szegedy (ALMSS) cite this as Theorem 69 (due to Arora and Safra)
and do not prove it; this module proves it.

The proof uses `N = 5r+1` selected columns (rather than the `10r` of ALMSS), which makes the
symbolic Berlekamp–Welch system wider than tall by exactly one column, so `exists_col_bw_cert`
(in `PCP.ALMSS.PolyMatrixKernel`) produces a nonzero certificate `(C, E)` unconditionally. The
price is a looser distance constant (`6ε` instead of `4ε`), which suffices for the constant-error
low-degree test.

The module sets up the row/column best polynomials and the relative distance, proves the union
bound `Δ(R,K) ≤ 2ε`, column selection, star-count bounds, the per-row Berlekamp–Welch decoding,
the clean-row consistency of the Lagrange interpolant, and finally `bivariate_stitch`.
-/

namespace PCP.ALMSS
section

open Probability Polynomial Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Relative Hamming distance of two bivariate tables over `F × F`. -/
def dist2 (A B : F → F → F) : ℝ :=
  eventProb (fun p : F × F => A p.1 p.2 ≠ B p.1 p.2)

/-- The best degree-`≤ r` polynomial for row `x` of `A`. -/
noncomputable def rowPoly (A : F → F → F) (r : ℕ) (x : F) : Polynomial F :=
  bestPoly (fun y => A x y) r

/-- The best degree-`≤ r` polynomial for column `y` of `A`. -/
noncomputable def colPoly (A : F → F → F) (r : ℕ) (y : F) : Polynomial F :=
  bestPoly (fun x => A x y) r

/-- The row-best table `R(x,y) = ρ_x(y)`. -/
def Rtab (A : F → F → F) (r : ℕ) : F → F → F := fun x y => (rowPoly A r x).eval y

/-- The column-best table `K(x,y) = κ_y(x)`. -/
def Ktab (A : F → F → F) (r : ℕ) : F → F → F := fun x y => (colPoly A r y).eval x

theorem rowPoly_natDegree_le (A : F → F → F) (r : ℕ) (x : F) :
    (rowPoly A r x).natDegree ≤ r := bestPoly_natDegree_le _ _

theorem colPoly_natDegree_le (A : F → F → F) (r : ℕ) (y : F) :
    (colPoly A r y).natDegree ≤ r := bestPoly_natDegree_le _ _

omit [Fintype F] [DecidableEq F] in
/-- The `i`-degree of `aeval (X i) q` is at most `deg q`. -/
theorem degreeOf_aeval_X_self_le (q : Polynomial F) (i : Fin 2) :
    MvPolynomial.degreeOf i (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) F) q)
      ≤ q.natDegree :=
  le_trans (MvPolynomial.degreeOf_le_totalDegree _ i) (RazSafra.totalDegree_aeval_X_coord_le q i)

omit [Fintype F] [DecidableEq F] in
/-- `aeval (X j) q` has no occurrence of variable `i ≠ j`. -/
theorem degreeOf_aeval_X_of_ne (q : Polynomial F) {i j : Fin 2} (h : i ≠ j) :
    MvPolynomial.degreeOf i (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) F) q) = 0 := by
  apply Nat.le_zero.mp
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le i _ _) ?_
  rw [Finset.sup_le_iff]
  intro e _
  refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.degreeOf_C, zero_add]
  exact le_of_eq (MvPolynomial.degreeOf_X_pow_of_ne e h)

/-- **Union bound (step 1 of `bivariate_stitch`).**  If `A` is `ε`-close to both the row-best
and column-best tables, then those tables are `2ε`-close to each other. -/
theorem dist_Rtab_Ktab_le (A : F → F → F) (r : ℕ) (ε : ℝ)
    (hR : dist2 A (Rtab A r) ≤ ε) (hK : dist2 A (Ktab A r) ≤ ε) :
    dist2 (Rtab A r) (Ktab A r) ≤ 2 * ε := by
  have hsub : ∀ p : F × F, (Rtab A r p.1 p.2 ≠ Ktab A r p.1 p.2) →
      (A p.1 p.2 ≠ Rtab A r p.1 p.2 ∨ A p.1 p.2 ≠ Ktab A r p.1 p.2) := by
    intro p h
    by_contra hc
    simp only [not_or, not_not] at hc
    exact h (hc.1.symm.trans hc.2)
  calc dist2 (Rtab A r) (Ktab A r)
      ≤ eventProb (fun p : F × F =>
          A p.1 p.2 ≠ Rtab A r p.1 p.2 ∨ A p.1 p.2 ≠ Ktab A r p.1 p.2) :=
        eventProb_mono hsub
    _ ≤ eventProb (fun p : F × F => A p.1 p.2 ≠ Rtab A r p.1 p.2)
          + eventProb (fun p : F × F => A p.1 p.2 ≠ Ktab A r p.1 p.2) :=
        eventProb_or_le _ _
    _ ≤ 2 * ε := by rw [dist2] at hR hK; linarith

/-- Column mismatch density: the fraction of rows on which `R` and `K` disagree at
column `y`. -/
def colMismatch (A : F → F → F) (r : ℕ) (y : F) : ℝ :=
  eventProb (fun x : F => Rtab A r x y ≠ Ktab A r x y)

theorem colMismatch_nonneg (A : F → F → F) (r : ℕ) (y : F) : 0 ≤ colMismatch A r y :=
  eventProb_nonneg _

/-- The average column-mismatch density is the relative distance `Δ(R,K)`. -/
theorem avg_colMismatch (A : F → F → F) (r : ℕ) :
    Probability.avg (colMismatch A r) = dist2 (Rtab A r) (Ktab A r) := by
  rw [dist2, eventProb_prod_eq_avg_left]; rfl

omit [DecidableEq F] in
/-- **Markov inequality** over the uniform distribution on `F`. -/
theorem eventProb_ge_le_avg_div (Z : F → ℝ) (hZ : ∀ y, 0 ≤ Z y) {c : ℝ} (hc : 0 < c) :
    eventProb (fun y : F => c ≤ Z y) ≤ Probability.avg Z / c := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable, le_div_iff₀ hc,
    div_mul_eq_mul_div, Probability.avg, div_le_div_iff_of_pos_right hcard]
  calc ((Finset.univ.filter (fun y => c ≤ Z y)).card : ℝ) * c
      = ∑ _y ∈ Finset.univ.filter (fun y => c ≤ Z y), c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ Finset.univ.filter (fun y => c ≤ Z y), Z y :=
        Finset.sum_le_sum (fun y hy => (Finset.mem_filter.mp hy).2)
    _ ≤ ∑ y, Z y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _ => hZ y)

/-- **Column selection (step 2 of `bivariate_stitch`).**  When `Δ(R,K) ≤ 2ε` and
`|F| ≥ 2(5r+1)`, there are `5r+1` columns each with mismatch density `< 4ε`. -/
theorem exists_low_mismatch_columns (A : F → F → F) (r : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hRK : dist2 (Rtab A r) (Ktab A r) ≤ 2 * ε) (hN : 2 * (5 * r + 1) ≤ Fintype.card F) :
    ∃ T : Finset F, T.card = 5 * r + 1 ∧ ∀ y ∈ T, colMismatch A r y < 4 * ε := by
  classical
  have hmarkov := eventProb_ge_le_avg_div (colMismatch A r) (colMismatch_nonneg A r)
    (c := 4 * ε) (by linarith)
  rw [avg_colMismatch] at hmarkov
  have hhalf : eventProb (fun y : F => 4 * ε ≤ colMismatch A r y) ≤ 1 / 2 := by
    refine hmarkov.trans ?_
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * ε)]; linarith
  set H : Finset F := Finset.univ.filter (fun y : F => 4 * ε ≤ colMismatch A r y) with hH
  -- The high-mismatch set has at most `|F|/2` columns.
  have hcardle : 2 * H.card ≤ Fintype.card F := by
    rw [eventProb_eq_filter_card_div, Finset.filter_congr_decidable, ← hH] at hhalf
    have hcard : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hcard] at hhalf
    have : 2 * (H.card : ℝ) ≤ (Fintype.card F : ℝ) := by linarith
    exact_mod_cast this
  -- Hence the complement (the low-mismatch columns) has at least `5r+1` elements.
  have hLcard : 5 * r + 1 ≤ (Finset.univ \ H).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hLcard
  refine ⟨T, hTcard, fun y hy => ?_⟩
  have hmem := hTsub hy
  rw [Finset.mem_sdiff] at hmem
  have hny : ¬ (4 * ε ≤ colMismatch A r y) := fun hc =>
    hmem.2 (by rw [hH]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hc⟩)
  exact not_le.mp hny

/-- Number of selected columns on which `R` and `K` disagree at row `x`. -/
def starCount (A : F → F → F) (r : ℕ) (T : Finset F) (x : F) : ℕ :=
  (T.filter (fun y => Rtab A r x y ≠ Ktab A r x y)).card

/-- Double counting of "stars": summing over rows equals summing over selected
columns. -/
theorem sum_starCount_eq (A : F → F → F) (r : ℕ) (T : Finset F) :
    (∑ x : F, starCount A r T x)
      = ∑ y ∈ T, (Finset.univ.filter (fun x : F => Rtab A r x y ≠ Ktab A r x y)).card := by
  simp only [starCount, Finset.card_filter]
  rw [Finset.sum_comm]

/-- The number of rows mismatching at a column equals `μ(y)·|F|`. -/
theorem card_mismatch_eq (A : F → F → F) (r : ℕ) (y : F) :
    ((Finset.univ.filter (fun x : F => Rtab A r x y ≠ Ktab A r x y)).card : ℝ)
      = colMismatch A r y * Fintype.card F := by
  have hcard : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : colMismatch A r y
      = ((Finset.univ.filter (fun x : F => Rtab A r x y ≠ Ktab A r x y)).card : ℝ)
        / Fintype.card F := by
    rw [colMismatch, eventProb_eq_filter_card_div, Finset.filter_congr_decidable]
  rw [h, div_mul_cancel₀ _ hcard]

/-- **Bad-rows bound.** The rows with more than `2r` stars among the selected columns `T` satisfy
`2r·|{x : 2r < stars(x)}| ≤ 4ε·|T|·|F|`, when every column of `T` has mismatch density `< 4ε`. -/
theorem badRows_card_lt (A : F → F → F) (r : ℕ) (T : Finset F) {ε : ℝ}
    (hTcol : ∀ y ∈ T, colMismatch A r y < 4 * ε) :
    (2 * (r : ℝ)) * (Finset.univ.filter (fun x : F => 2 * r < starCount A r T x)).card
      ≤ 4 * ε * T.card * Fintype.card F := by
  classical
  set B := Finset.univ.filter (fun x : F => 2 * r < starCount A r T x) with hB
  have hstep1 : (2 * r) * B.card ≤ ∑ x : F, starCount A r T x := by
    calc (2 * r) * B.card = ∑ _x ∈ B, 2 * r := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ B, starCount A r T x := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have := (Finset.mem_filter.mp hx).2; omega
      _ ≤ ∑ x : F, starCount A r T x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => Nat.zero_le _)
  have hstep2 : ((∑ x : F, starCount A r T x : ℕ) : ℝ) ≤ 4 * ε * T.card * Fintype.card F := by
    rw [sum_starCount_eq, Nat.cast_sum]
    calc (∑ y ∈ T, ((Finset.univ.filter (fun x : F => Rtab A r x y ≠ Ktab A r x y)).card : ℝ))
        = ∑ y ∈ T, colMismatch A r y * Fintype.card F :=
          Finset.sum_congr rfl (fun y _ => card_mismatch_eq A r y)
      _ ≤ ∑ y ∈ T, 4 * ε * Fintype.card F := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have hcard : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
          nlinarith [hTcol y hy, hcard]
      _ = 4 * ε * T.card * Fintype.card F := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hstep1' : ((2 * r * B.card : ℕ) : ℝ) ≤ ((∑ x : F, starCount A r T x : ℕ) : ℝ) := by
    exact_mod_cast hstep1
  calc (2 * (r : ℝ)) * B.card = ((2 * r * B.card : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((∑ x : F, starCount A r T x : ℕ) : ℝ) := hstep1'
    _ ≤ 4 * ε * T.card * Fintype.card F := hstep2

/-- **Star-count threshold bound.** For any threshold `k`, if every column of `T` has mismatch
density `< 4ε`, then `k·|{x : k ≤ stars(x)}| ≤ 4ε·|T|·|F|`. -/
theorem starCount_card_mul_le (A : F → F → F) (r : ℕ) (T : Finset F) {ε : ℝ} (k : ℕ)
    (hTcol : ∀ y ∈ T, colMismatch A r y < 4 * ε) :
    (k : ℝ) * ((Finset.univ.filter (fun x : F => k ≤ starCount A r T x)).card)
      ≤ 4 * ε * T.card * Fintype.card F := by
  classical
  set B := Finset.univ.filter (fun x : F => k ≤ starCount A r T x) with hB
  have hstep1 : (k * B.card : ℕ) ≤ ∑ x : F, starCount A r T x := by
    calc (k * B.card : ℕ) = ∑ _x ∈ B, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ B, starCount A r T x :=
          Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x : F, starCount A r T x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => Nat.zero_le _)
  have hstep2 : ((∑ x : F, starCount A r T x : ℕ) : ℝ) ≤ 4 * ε * T.card * Fintype.card F := by
    rw [sum_starCount_eq, Nat.cast_sum]
    calc (∑ y ∈ T, ((Finset.univ.filter (fun x : F => Rtab A r x y ≠ Ktab A r x y)).card : ℝ))
        = ∑ y ∈ T, colMismatch A r y * Fintype.card F :=
          Finset.sum_congr rfl (fun y _ => card_mismatch_eq A r y)
      _ ≤ ∑ y ∈ T, 4 * ε * Fintype.card F := by
          refine Finset.sum_le_sum (fun y hy => ?_)
          have hcard : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
          nlinarith [hTcol y hy, hcard]
      _ = 4 * ε * T.card * Fintype.card F := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc (k : ℝ) * B.card = ((k * B.card : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((∑ x : F, starCount A r T x : ℕ) : ℝ) := by exact_mod_cast hstep1
    _ ≤ 4 * ε * T.card * Fintype.card F := hstep2

/-- The bivariate Lagrange interpolant of column polynomials `S` over node set `s`:
`G(X₀, X₁) = ∑_{a ∈ s} λ_a(X₁) · S_a(X₀)`. -/
noncomputable def bivInterp (s : Finset F) (S : F → Polynomial F) : MvPolynomial (Fin 2) F :=
  ∑ a ∈ s, Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) (Lagrange.basis s id a)
    * Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) (S a)

omit [Fintype F] in
theorem degreeOf_zero_bivInterp_le (s : Finset F) (S : F → Polynomial F) (r : ℕ)
    (hS : ∀ a ∈ s, (S a).natDegree ≤ r) :
    MvPolynomial.degreeOf 0 (bivInterp s S) ≤ r := by
  rw [bivInterp]
  refine le_trans (MvPolynomial.degreeOf_sum_le 0 _ _) ?_
  rw [Finset.sup_le_iff]
  intro a ha
  refine le_trans (MvPolynomial.degreeOf_mul_le 0 _ _) ?_
  rw [degreeOf_aeval_X_of_ne _ (by decide : (0 : Fin 2) ≠ 1), zero_add]
  exact le_trans (degreeOf_aeval_X_self_le (S a) 0) (hS a ha)

omit [Fintype F] in
theorem degreeOf_one_bivInterp_le (s : Finset F) (S : F → Polynomial F) (r : ℕ)
    (hr : s.card ≤ r + 1) :
    MvPolynomial.degreeOf 1 (bivInterp s S) ≤ r := by
  classical
  rw [bivInterp]
  refine le_trans (MvPolynomial.degreeOf_sum_le 1 _ _) ?_
  rw [Finset.sup_le_iff]
  intro a ha
  refine le_trans (MvPolynomial.degreeOf_mul_le 1 _ _) ?_
  rw [degreeOf_aeval_X_of_ne _ (by decide : (1 : Fin 2) ≠ 0), add_zero]
  refine le_trans (degreeOf_aeval_X_self_le (Lagrange.basis s id a) 1) ?_
  rw [Lagrange.natDegree_basis (Set.injOn_id _) ha]; omega

omit [Fintype F] in
/-- The interpolant reproduces the column polynomial `S_a` at node `a`. -/
theorem eval_bivInterp_node (s : Finset F) (S : F → Polynomial F) (x : F) {a : F} (ha : a ∈ s) :
    MvPolynomial.eval ![x, a] (bivInterp s S) = (S a).eval x := by
  classical
  rw [bivInterp, map_sum, Finset.sum_eq_single_of_mem a ha]
  · rw [map_mul, RazSafra.eval_aeval_X_coord, RazSafra.eval_aeval_X_coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (Lagrange.basis s id a).eval a = 1 := Lagrange.eval_basis_self (Set.injOn_id _) ha
    rw [h1]; ring
  · intro b _ hba
    rw [map_mul, RazSafra.eval_aeval_X_coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (Lagrange.basis s id b).eval a = 0 := Lagrange.eval_basis_of_ne (v := id) hba ha
    rw [h0]; ring

/-- Per-row `C` polynomial `Cₓ(Y) = ∑_{col ≤ 3r} v(col)(x)·Y^col` (the `C`-block of the
BW certificate `v`, with the row value `x` plugged into the `F[X]` coefficients). -/
noncomputable def rowC (r : ℕ) (v : Fin (5 * r + 1 + 1) → Polynomial F) (x : F) : Polynomial F :=
  ∑ col : Fin (5 * r + 1 + 1),
    if (col : ℕ) ≤ 3 * r then Polynomial.monomial (col : ℕ) ((v col).eval x) else 0

/-- Per-row error-locator `Eₓ(Y) = ∑_{col > 3r} v(col)(x)·Y^{col-(3r+1)}`. -/
noncomputable def rowE (r : ℕ) (v : Fin (5 * r + 1 + 1) → Polynomial F) (x : F) : Polynomial F :=
  ∑ col : Fin (5 * r + 1 + 1),
    if (col : ℕ) ≤ 3 * r then 0
    else Polynomial.monomial ((col : ℕ) - (3 * r + 1)) ((v col).eval x)

omit [Fintype F] [DecidableEq F] in
theorem rowC_natDegree_le (r : ℕ) (v : Fin (5 * r + 1 + 1) → Polynomial F) (x : F) :
    (rowC r v x).natDegree ≤ 3 * r := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun col _ => ?_)
  by_cases h : (col : ℕ) ≤ 3 * r
  · rw [ite_eq_left h]; exact le_trans (Polynomial.natDegree_monomial_le _) h
  · rw [ite_eq_right h, Polynomial.natDegree_zero]; exact Nat.zero_le _

omit [Fintype F] [DecidableEq F] in
theorem rowE_natDegree_le (r : ℕ) (v : Fin (5 * r + 1 + 1) → Polynomial F) (x : F) :
    (rowE r v x).natDegree ≤ 2 * r := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun col _ => ?_)
  by_cases h : (col : ℕ) ≤ 3 * r
  · rw [ite_eq_left h, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · rw [ite_eq_right h]
    refine le_trans (Polynomial.natDegree_monomial_le _) ?_
    have := col.isLt; omega

omit [Fintype F] [DecidableEq F] in
/-- **Per-row scalar Berlekamp–Welch identity.**  Evaluating the symbolic BW equation
at the row value `x` gives `Cₓ(aᵢ) = Sᵢ(x)·Eₓ(aᵢ)` at each selected column `aᵢ`. -/
theorem rowBW_identity (r : ℕ) (a : Fin (5 * r + 1) → F) (S : Fin (5 * r + 1) → Polynomial F)
    (v : Fin (5 * r + 1 + 1) → Polynomial F)
    (hbw : ∀ i : Fin (5 * r + 1), ∑ col : Fin (5 * r + 1 + 1),
      (if (col : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (col : ℕ))
        else -Polynomial.C ((a i) ^ ((col : ℕ) - (3 * r + 1))) * S i) * v col = 0)
    (x : F) (i : Fin (5 * r + 1)) :
    (rowC r v x).eval (a i) = (S i).eval x * (rowE r v x).eval (a i) := by
  have h := congrArg (Polynomial.eval x) (hbw i)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at h
  rw [← sub_eq_zero, ← h, rowC, rowE, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun col _ => ?_)
  by_cases hc : (col : ℕ) ≤ 3 * r
  · simp only [hc, ite_eq_left, Polynomial.eval_monomial, Polynomial.eval_zero,
      mul_zero, sub_zero, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  · simp only [hc, ite_eq_right, Polynomial.eval_monomial, Polynomial.eval_zero,
      zero_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, not_false_iff]
    ring

omit [Fintype F] in
/-- **Per-row Berlekamp–Welch decode.**  If a degree-`≤ r` polynomial `ρ` (the row-best
`ρ_x`) agrees with `Sᵢ(x)` on `≥ 3r+1` selected columns, then `Cₓ = Eₓ·ρ` identically:
the difference `Cₓ - Eₓ·ρ` has degree `≤ 3r` and vanishes at the `> 3r` agreement
columns. -/
theorem rowDecode (r : ℕ) (a : Fin (5 * r + 1) → F) (hinj : Function.Injective a)
    (S : Fin (5 * r + 1) → Polynomial F) (v : Fin (5 * r + 1 + 1) → Polynomial F)
    (hbw : ∀ i : Fin (5 * r + 1), ∑ col : Fin (5 * r + 1 + 1),
      (if (col : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (col : ℕ))
        else -Polynomial.C ((a i) ^ ((col : ℕ) - (3 * r + 1))) * S i) * v col = 0)
    (x : F) (ρ : Polynomial F) (hρdeg : ρ.natDegree ≤ r)
    (T₀ : Finset (Fin (5 * r + 1))) (hT₀card : 3 * r + 1 ≤ T₀.card)
    (hagree : ∀ i ∈ T₀, ρ.eval (a i) = (S i).eval x) :
    rowC r v x = rowE r v x * ρ := by
  have hbw' := rowBW_identity r a S v hbw x
  rw [← sub_eq_zero]
  have hdeg : (rowC r v x - rowE r v x * ρ).natDegree ≤ 3 * r := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [max_le_iff]
    refine ⟨rowC_natDegree_le r v x, le_trans Polynomial.natDegree_mul_le ?_⟩
    have := rowE_natDegree_le r v x; omega
  refine eq_zero_of_eval_eq_zero_of_card_gt _ (T₀.image a) ?_ ?_
  · rw [Finset.card_image_of_injective _ hinj]; omega
  · intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    rw [Polynomial.eval_sub, Polynomial.eval_mul, hbw' i, hagree i hi]
    ring

omit [Fintype F] in
/-- General evaluation of the bivariate interpolant. -/
theorem eval_bivInterp (s : Finset F) (S : F → Polynomial F) (x y : F) :
    MvPolynomial.eval ![x, y] (bivInterp s S)
      = ∑ a ∈ s, (Lagrange.basis s id a).eval y * (S a).eval x := by
  classical
  rw [bivInterp, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_mul, RazSafra.eval_aeval_X_coord, RazSafra.eval_aeval_X_coord]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The restriction of the interpolant `G` to column `y`, as a univariate polynomial
in the row variable: `colRestr s S y (X) = G(X, y)`. -/
noncomputable def colRestr (s : Finset F) (S : F → Polynomial F) (y : F) : Polynomial F :=
  ∑ a ∈ s, (Lagrange.basis s id a).eval y • S a

omit [Fintype F] in
theorem colRestr_natDegree_le (s : Finset F) (S : F → Polynomial F) (y : F) (r : ℕ)
    (hS : ∀ a ∈ s, (S a).natDegree ≤ r) : (colRestr s S y).natDegree ≤ r := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha => ?_)
  rw [smul_eq_C_mul]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]; exact hS a ha

omit [Fintype F] in
/-- `G(x, y) = colRestr(y)(x)`. -/
theorem eval_colRestr (s : Finset F) (S : F → Polynomial F) (x y : F) :
    MvPolynomial.eval ![x, y] (bivInterp s S) = (colRestr s S y).eval x := by
  rw [eval_bivInterp, colRestr, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Polynomial.eval_smul, smul_eq_mul]

/-- The column error-locator at column value `y`, as a polynomial in the row variable:
`colE(y)(x) = Eₓ(y)`.  Node `y` is usable iff `colE(y) ≢ 0`. -/
noncomputable def colE (r : ℕ) (v : Fin (5 * r + 1 + 1) → Polynomial F) (y : F) : Polynomial F :=
  ∑ col : Fin (5 * r + 1 + 1),
    if (col : ℕ) ≤ 3 * r then 0
    else Polynomial.C (y ^ ((col : ℕ) - (3 * r + 1))) * v col

omit [Fintype F] [DecidableEq F] in
/-- `colE(y)(x) = Eₓ(y)`: the column locator at `y`, evaluated at row `x`, is the per-row
locator `Eₓ` evaluated at `y`. -/
theorem colE_eval (r : ℕ) (v : Fin (5 * r + 1 + 1) → Polynomial F) (y x : F) :
    (colE r v y).eval x = (rowE r v x).eval y := by
  rw [colE, rowE, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun col _ => ?_)
  by_cases h : (col : ℕ) ≤ 3 * r
  · rw [ite_eq_left h, ite_eq_left h, Polynomial.eval_zero, Polynomial.eval_zero]
  · rw [ite_eq_right h, ite_eq_right h, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_monomial,
      mul_comm]

omit [Fintype F] [DecidableEq F] in
theorem colE_natDegree_le (r : ℕ) (v : Fin (5 * r + 1 + 1) → Polynomial F) (y : F)
    (hvdeg : ∀ col, (v col).natDegree ≤ (5 * r + 1) * r) :
    (colE r v y).natDegree ≤ (5 * r + 1) * r := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun col _ => ?_)
  by_cases h : (col : ℕ) ≤ 3 * r
  · rw [ite_eq_left h, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · rw [ite_eq_right h]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]; exact hvdeg col

/-- The restriction of the interpolant `G` to row `x`, as a univariate polynomial in
the column variable: `rowRestr s S x (Y) = G(x, Y)`. -/
noncomputable def rowRestr (s : Finset F) (S : F → Polynomial F) (x : F) : Polynomial F :=
  ∑ a ∈ s, (S a).eval x • Lagrange.basis s id a

omit [Fintype F] in
theorem rowRestr_natDegree_le (s : Finset F) (S : F → Polynomial F) (x : F) (r : ℕ)
    (hs : s.card ≤ r + 1) : (rowRestr s S x).natDegree ≤ r := by
  classical
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha => ?_)
  rw [smul_eq_C_mul]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add, Lagrange.natDegree_basis (Set.injOn_id _) ha]
  omega

omit [Fintype F] in
/-- `G(x, y) = rowRestr(x)(y)`. -/
theorem eval_rowRestr (s : Finset F) (S : F → Polynomial F) (x y : F) :
    (rowRestr s S x).eval y = MvPolynomial.eval ![x, y] (bivInterp s S) := by
  rw [eval_bivInterp, rowRestr, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Polynomial.eval_smul, smul_eq_mul, mul_comm]

omit [Fintype F] in
/-- `G(x, aⱼ) = Sⱼ(x)` at an interpolation node `aⱼ`. -/
theorem rowRestr_eval_node (s : Finset F) (S : F → Polynomial F) (x : F) {a : F} (ha : a ∈ s) :
    (rowRestr s S x).eval a = (S a).eval x := by
  rw [eval_rowRestr, eval_bivInterp_node s S x ha]

omit [Fintype F] in
/-- **Good node selection.**  From the certificate's nonzero `E`-block, at least `3r+1`
selected columns `aⱼ` have `colE(aⱼ) ≢ 0`; pick `r+1` of them as interpolation nodes. -/
theorem exists_good_node_set (r : ℕ) (a : Fin (5 * r + 1) → F) (hinj : Function.Injective a)
    (v : Fin (5 * r + 1 + 1) → Polynomial F)
    (hE : ∃ ecol : Fin (5 * r + 1 + 1), 3 * r + 1 ≤ (ecol : ℕ) ∧ v ecol ≠ 0) :
    ∃ nodes : Finset (Fin (5 * r + 1)), nodes.card = r + 1 ∧
      ∀ j ∈ nodes, colE r v (a j) ≠ 0 := by
  classical
  obtain ⟨ecol, hge, hne⟩ := hE
  set Q : Polynomial (Polynomial F) :=
    ∑ col : Fin (5 * r + 1 + 1),
      Polynomial.monomial ((col : ℕ) - (3 * r + 1)) (if (col : ℕ) ≤ 3 * r then 0 else v col)
    with hQ
  have hcolE_Q : ∀ y, colE r v y = Q.eval (Polynomial.C y) := by
    intro y
    rw [colE, hQ, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl (fun col _ => ?_)
    rw [Polynomial.eval_monomial]
    by_cases h : (col : ℕ) ≤ 3 * r
    · rw [ite_eq_left h, ite_eq_left h, zero_mul]
    · rw [ite_eq_right h, ite_eq_right h, ← Polynomial.C_pow, mul_comm]
  have hQdeg : Q.natDegree ≤ 2 * r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun col _ => ?_)
    refine le_trans (Polynomial.natDegree_monomial_le _) ?_
    have := col.isLt; omega
  have hQne : Q ≠ 0 := by
    intro h0
    apply hne
    have hcoeff : Q.coeff ((ecol : ℕ) - (3 * r + 1)) = v ecol := by
      rw [hQ, Polynomial.finsetSum_coeff, Finset.sum_eq_single ecol]
      · rw [Polynomial.coeff_monomial_same, ite_eq_right (by omega : ¬ (ecol : ℕ) ≤ 3 * r)]
      · intro b _ hb
        rw [Polynomial.coeff_monomial_apply]
        by_cases hble : (b : ℕ) ≤ 3 * r
        · rw [ite_eq_left hble, ite_self]
        · rw [ite_eq_right hble, ite_eq_right]
          intro heq
          exact hb (Fin.val_injective (by omega : (b : ℕ) = ecol))
      · intro hcontra; exact absurd (Finset.mem_univ ecol) hcontra
    rw [← hcoeff, h0, Polynomial.coeff_zero]
  have hZcard : (Finset.univ.filter (fun j => colE r v (a j) = 0)).card ≤ 2 * r := by
    by_contra hgt
    rw [not_le] at hgt
    apply hQne
    refine eq_zero_of_eval_eq_zero_of_card_gt Q
      ((Finset.univ.filter (fun j => colE r v (a j) = 0)).image (fun j => Polynomial.C (a j)))
      ?_ ?_
    · rw [Finset.card_image_of_injective _ (fun x y h => hinj (Polynomial.C_injective h))]
      omega
    · intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨j, hj, rfl⟩ := hb
      rw [← hcolE_Q]
      exact (Finset.mem_filter.mp hj).2
  have hcompl : r + 1 ≤ (Finset.univ.filter (fun j => colE r v (a j) ≠ 0)).card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (5 * r + 1)))) (p := fun j => colE r v (a j) = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have heq : (Finset.univ.filter (fun j => ¬ colE r v (a j) = 0)).card
        = (Finset.univ.filter (fun j => colE r v (a j) ≠ 0)).card := rfl
    omega
  obtain ⟨nodes, hsub, hcard⟩ := Finset.exists_subset_card_eq hcompl
  exact ⟨nodes, hcard, fun j hj => (Finset.mem_filter.mp (hsub hj)).2⟩

omit [Fintype F] [DecidableEq F] in
/-- **Node decode.**  Given `Cₓ = Eₓ·ρ` and `Eₓ(aⱼ) ≠ 0`, the row-best polynomial
recovers the column value: `ρ(aⱼ) = Sⱼ(x)`. -/
theorem rowNodeDecode (r : ℕ) (a : Fin (5 * r + 1) → F) (S : Fin (5 * r + 1) → Polynomial F)
    (v : Fin (5 * r + 1 + 1) → Polynomial F)
    (hbw : ∀ i : Fin (5 * r + 1), ∑ col : Fin (5 * r + 1 + 1),
      (if (col : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (col : ℕ))
        else -Polynomial.C ((a i) ^ ((col : ℕ) - (3 * r + 1))) * S i) * v col = 0)
    (x : F) (ρ : Polynomial F) (hCE : rowC r v x = rowE r v x * ρ)
    (j : Fin (5 * r + 1)) (hEj : (rowE r v x).eval (a j) ≠ 0) :
    ρ.eval (a j) = (S j).eval x := by
  have hbwj := rowBW_identity r a S v hbw x j
  rw [hCE, Polynomial.eval_mul, mul_comm ((S j).eval x)] at hbwj
  exact mul_left_cancel₀ hEj hbwj

/-- Two degree-`≤r` polynomials agreeing on `> r` points are equal. -/
theorem eq_of_agree_on_nodes (s : Finset F) (p q : Polynomial F) (r : ℕ)
    (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ r) (hs : r < s.card)
    (hagree : ∀ b ∈ s, p.eval b = q.eval b) : p = q :=
  RazSafra.univariate_eq_of_agree_card_gt (fun t => p.eval t) p q r hp hq s hs
    (fun _ _ => rfl) (fun b hb => hagree b hb)

/-- **Clean-row consistency.**  On a clean row `x` (good — `≥3r+1` non-star columns —
and `E`-nice at all nodes), the row restriction of the interpolant equals the row-best
polynomial: `G(x, ·) = ρ_x`. -/
theorem cleanRow_rowRestr_eq (A : F → F → F) (r : ℕ) (a : Fin (5 * r + 1) → F)
    (hinj : Function.Injective a) (v : Fin (5 * r + 1 + 1) → Polynomial F)
    (hbw : ∀ i : Fin (5 * r + 1), ∑ col : Fin (5 * r + 1 + 1),
      (if (col : ℕ) ≤ 3 * r then Polynomial.C ((a i) ^ (col : ℕ))
        else -Polynomial.C ((a i) ^ ((col : ℕ) - (3 * r + 1))) * colPoly A r (a i)) * v col = 0)
    (nodes : Finset (Fin (5 * r + 1))) (hnodescard : nodes.card = r + 1) (x : F)
    (hgood : 3 * r + 1 ≤
      (Finset.univ.filter (fun i => Rtab A r x (a i) = Ktab A r x (a i))).card)
    (hEnice : ∀ j ∈ nodes, (rowE r v x).eval (a j) ≠ 0) :
    rowRestr (nodes.image a) (colPoly A r) x = rowPoly A r x := by
  classical
  set S : Fin (5 * r + 1) → Polynomial F := fun i => colPoly A r (a i) with hS
  have hagreeT₀ : ∀ i ∈ Finset.univ.filter (fun i => Rtab A r x (a i) = Ktab A r x (a i)),
      (rowPoly A r x).eval (a i) = (S i).eval x := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp only [Rtab, Ktab] at h
    exact h
  have hCE : rowC r v x = rowE r v x * rowPoly A r x :=
    rowDecode r a hinj S v hbw x (rowPoly A r x) (rowPoly_natDegree_le A r x) _ hgood hagreeT₀
  refine eq_of_agree_on_nodes (nodes.image a) _ _ r ?_ (rowPoly_natDegree_le A r x) ?_ ?_
  · exact rowRestr_natDegree_le _ _ _ _
      (by rw [Finset.card_image_of_injective _ hinj, hnodescard])
  · rw [Finset.card_image_of_injective _ hinj, hnodescard]; omega
  · intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [rowRestr_eval_node _ _ _ (Finset.mem_image_of_mem a hj)]
    exact (rowNodeDecode r a S v hbw x (rowPoly A r x) hCE j (hEnice j hj)).symm

/-- The number of field roots of a nonzero polynomial is at most its degree. -/
theorem card_eval_zero_le (p : Polynomial F) (hp : p ≠ 0) :
    (Finset.univ.filter (fun x : F => p.eval x = 0)).card ≤ p.natDegree := by
  classical
  have hsub : Finset.univ.filter (fun x : F => p.eval x = 0) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hx).2
  calc (Finset.univ.filter (fun x : F => p.eval x = 0)).card
      ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card p.roots := p.roots.toFinset_card_le
    _ ≤ p.natDegree := p.card_roots'

omit [DecidableEq F] in
omit [Field F] [DecidableEq F] in
/-- Triangle inequality for the bivariate relative distance. -/
theorem dist2_triangle (A B C : F → F → F) : dist2 A C ≤ dist2 A B + dist2 B C := by
  refine le_trans (eventProb_mono ?_) (eventProb_or_le _ _)
  intro p h
  by_contra hc
  simp only [not_or, not_not] at hc
  exact h (hc.1.trans hc.2)

omit [Fintype F] in
/-- Two distinct degree-`≤r` polynomials agree on at most `r` of the columns `aᵢ`. -/
theorem card_agree_le (r : ℕ) (a : Fin (5 * r + 1) → F) (hinj : Function.Injective a)
    (p q : Polynomial F) (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ r) (hpq : p ≠ q) :
    (Finset.univ.filter (fun i => p.eval (a i) = q.eval (a i))).card ≤ r := by
  classical
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hsub : (Finset.univ.filter (fun i => p.eval (a i) = q.eval (a i))).image a
      ⊆ (p - q).roots.toFinset := by
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hd, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hi).2
  calc (Finset.univ.filter (fun i => p.eval (a i) = q.eval (a i))).card
      = ((Finset.univ.filter (fun i => p.eval (a i) = q.eval (a i))).image a).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (p - q).roots := (p - q).roots.toFinset_card_le
    _ ≤ (p - q).natDegree := (p - q).card_roots'
    _ ≤ r := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hp hq)

/-- **Bad rows carry many stars.**  If the column-consistency `G(X,aᵢ)=Sᵢ(X)` holds and
the row restriction differs from the row-best polynomial, then at least `4r+1` of the
selected columns are stars. -/
theorem badRow_starCount (A : F → F → F) (r : ℕ) (a : Fin (5 * r + 1) → F)
    (hinj : Function.Injective a) (nodes : Finset (Fin (5 * r + 1))) (hnodescard : nodes.card = r + 1)
    (hcons : ∀ i, colRestr (nodes.image a) (colPoly A r) (a i) = colPoly A r (a i))
    (x : F) (hbad : rowRestr (nodes.image a) (colPoly A r) x ≠ rowPoly A r x) :
    4 * r + 1 ≤ (Finset.univ.filter (fun i => Rtab A r x (a i) ≠ Ktab A r x (a i))).card := by
  classical
  set p := rowRestr (nodes.image a) (colPoly A r) x with hp
  set q := rowPoly A r x with hq
  have hKp : ∀ i, Ktab A r x (a i) = p.eval (a i) := by
    intro i
    show (colPoly A r (a i)).eval x = p.eval (a i)
    rw [← hcons i, ← eval_colRestr, ← eval_rowRestr]
  have hRq : ∀ i, Rtab A r x (a i) = q.eval (a i) := fun i => rfl
  have hfiltereq : (Finset.univ.filter (fun i => Rtab A r x (a i) ≠ Ktab A r x (a i)))
      = Finset.univ.filter (fun i => ¬ p.eval (a i) = q.eval (a i)) := by
    refine Finset.filter_congr (fun i _ => ?_)
    rw [hKp i, hRq i]
    exact ⟨fun h he => h he.symm, fun h he => h he.symm⟩
  rw [hfiltereq]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (5 * r + 1)))) (p := fun i => p.eval (a i) = q.eval (a i))
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hagree := card_agree_le r a hinj p q
    (rowRestr_natDegree_le _ _ _ _ (by rw [Finset.card_image_of_injective _ hinj, hnodescard]))
    (rowPoly_natDegree_le A r x) hbad
  omega

/-- **Arora–Safra bivariate stitching (ALMSS Theorem 69).**

If `A` agrees with its row-best table `R` and column-best table `K` except on an
`ε`-fraction, with `ε ≤ 1/20` and `150·r³ ≤ |F|`, then there is a
bivariate polynomial `G` of degree `≤ r` in each variable with `Δ(A, G) ≤ 6ε`.

For `ε = 0` the interpolant of the column-best polynomials works directly. For `ε > 0` the
proof takes `N = 5r+1`:
1. union bound `Δ(R,K) ≤ 2ε` (`dist_Rtab_Ktab_le`);
2. select `N` columns `a i`, each with mismatch density `< 4ε` (`exists_low_mismatch_columns`);
3. take a nonzero degree-bounded certificate `(C,E) ∈ F[X][Y]` of the symbolic
   Berlekamp–Welch system (`5r+2` unknowns, `5r+1` equations; `exists_col_bw_cert`) and choose
   `r+1` of the columns as nodes at which the column locator is nonzero
   (`exists_good_node_set`);
4. let `G = ∑_j λ_j(Y)·κ_{a_j}(X)` be the interpolant of the column-best polynomials at the
   nodes; each column restriction `G(·, a i)` equals `κ_{a i}`, because both agree on more than
   `r` rows (rows with at most `2r` stars, nonzero locator at the nodes, and no star at `a i`,
   on which `cleanRow_rowRestr_eq` applies);
5. a row where `G(x, ·) ≠ ρ_x` has at least `4r+1` stars (`badRow_starCount`), so by
   `starCount_card_mul_le` such rows have density `≤ 5ε`; hence `Δ(R,G) ≤ 5ε` and
   `Δ(A,G) ≤ ε + 5ε = 6ε`. -/
theorem bivariate_stitch (A : F → F → F) (r : ℕ) (ε : ℝ)
    (hq : 150 * r ^ 3 ≤ Fintype.card F) (hε : ε ≤ 1 / 20)
    (hR : dist2 A (Rtab A r) ≤ ε) (hK : dist2 A (Ktab A r) ≤ ε) :
    ∃ G : MvPolynomial (Fin 2) F,
      MvPolynomial.degreeOf 0 G ≤ r ∧ MvPolynomial.degreeOf 1 G ≤ r ∧
        dist2 A (fun x y => MvPolynomial.eval ![x, y] G) ≤ 6 * ε := by
  classical
  have hε0 : 0 ≤ ε := le_trans (eventProb_nonneg _) hR
  rcases eq_or_lt_of_le hε0 with hεeq | hεpos
  · -- `ε = 0`: `A` agrees exactly with the interpolant of its column-best polynomials.
    have hε0' : ε = 0 := hεeq.symm
    have hAR : ∀ x y, A x y = Rtab A r x y := by
      have h0 : dist2 A (Rtab A r) = 0 := le_antisymm (hε0' ▸ hR) (eventProb_nonneg _)
      rw [dist2, eventProb_eq_zero_iff_forall_not] at h0
      intro x y; simpa using h0 (x, y)
    have hAK : ∀ x y, A x y = Ktab A r x y := by
      have h0 : dist2 A (Ktab A r) = 0 := le_antisymm (hε0' ▸ hK) (eventProb_nonneg _)
      rw [dist2, eventProb_eq_zero_iff_forall_not] at h0
      intro x y; simpa using h0 (x, y)
    have hr1F : r + 1 ≤ Fintype.card F := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; have := Fintype.one_lt_card (α := F); omega
      · have hr3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r; omega
    obtain ⟨s, _, hscard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset F)) (n := r + 1) (by rw [Finset.card_univ]; exact hr1F)
    refine ⟨bivInterp s (colPoly A r),
      degreeOf_zero_bivInterp_le _ _ r (fun b _ => colPoly_natDegree_le A r b),
      degreeOf_one_bivInterp_le _ _ r (by rw [hscard]), ?_⟩
    rw [hε0', mul_zero, dist2]
    refine le_of_eq ((eventProb_eq_zero_iff_forall_not _).mpr (fun p => ?_))
    -- `ρ_{p.1} = G(p.1, ·)` since both agree on the `r+1` nodes.
    have hagree : rowPoly A r p.1 = rowRestr s (colPoly A r) p.1 := by
      refine eq_of_agree_on_nodes s _ _ r (rowPoly_natDegree_le A r p.1)
        (rowRestr_natDegree_le _ _ _ r (by rw [hscard])) (by rw [hscard]; omega) (fun b hb => ?_)
      rw [rowRestr_eval_node _ _ _ hb]
      exact (hAR p.1 b).symm.trans (hAK p.1 b)
    simp only [not_not]
    rw [hAR p.1 p.2]
    show (rowPoly A r p.1).eval p.2
      = MvPolynomial.eval ![p.1, p.2] (bivInterp s (colPoly A r))
    rw [hagree, eval_rowRestr]
  -- Main case: `ε > 0` (any `r`).
  have hRK := dist_Rtab_Ktab_le A r ε hR hK
  have hNle : 2 * (5 * r + 1) ≤ Fintype.card F := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; have := Fintype.one_lt_card (α := F); omega
    · refine le_trans ?_ hq
      have hr3 : r ≤ r ^ 3 := Nat.le_self_pow (by norm_num) r
      omega
  obtain ⟨T, hTcard, hTmis⟩ := exists_low_mismatch_columns A r hεpos hRK hNle
  set e : Fin (5 * r + 1) ≃ T := (T.equivFinOfCardEq hTcard).symm with he
  set a : Fin (5 * r + 1) → F := fun i => (e i : F) with ha
  have ha_inj : Function.Injective a := fun i j h => e.injective (Subtype.ext h)
  have ha_mem : ∀ i, a i ∈ T := fun i => (e i).2
  obtain ⟨v, hvdeg, hE, hbw⟩ :=
    exists_col_bw_cert r a ha_inj (fun i => colPoly A r (a i))
      (fun i => colPoly_natDegree_le A r (a i))
  obtain ⟨nodes, hnodescard, hnodesE⟩ := exists_good_node_set r a ha_inj v hE
  refine ⟨bivInterp (nodes.image a) (colPoly A r), ?_, ?_, ?_⟩
  · exact degreeOf_zero_bivInterp_le _ _ r (fun b _ => colPoly_natDegree_le A r b)
  · refine degreeOf_one_bivInterp_le _ _ r ?_
    rw [Finset.card_image_of_injective _ ha_inj, hnodescard]
  · -- Distance bound.
    have hTeq : Finset.image a Finset.univ = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; rw [Finset.mem_image] at hy; obtain ⟨i, _, rfl⟩ := hy; exact ha_mem i
      · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin, hTcard]
    have hstar : ∀ x, starCount A r T x
        = (Finset.univ.filter (fun i => Rtab A r x (a i) ≠ Ktab A r x (a i))).card := by
      intro x
      simp only [starCount]
      rw [← hTeq, Finset.filter_image, Finset.card_image_of_injective _ ha_inj]
    have hcons : ∀ i, colRestr (nodes.image a) (colPoly A r) (a i) = colPoly A r (a i) := by
      intro i
      set W : Finset F := Finset.univ.filter (fun x =>
        3 * r + 1 ≤ (Finset.univ.filter (fun j => Rtab A r x (a j) = Ktab A r x (a j))).card
        ∧ (∀ j ∈ nodes, (rowE r v x).eval (a j) ≠ 0)
        ∧ Rtab A r x (a i) = Ktab A r x (a i)) with hW
      refine eq_of_agree_on_nodes W _ _ r
        (colRestr_natDegree_le _ _ _ r (fun b _ => colPoly_natDegree_le A r b))
        (colPoly_natDegree_le A r (a i)) ?_ ?_
      · -- `W` has more than `r` rows.
        classical
        have hcardF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
        have hns : ∀ x, (Finset.univ.filter
            (fun j => Rtab A r x (a j) = Ktab A r x (a j))).card + starCount A r T x = 5 * r + 1 := by
          intro x
          rw [hstar x]
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (5 * r + 1))))
            (p := fun j => Rtab A r x (a j) = Ktab A r x (a j))
          rw [Finset.card_univ, Fintype.card_fin] at h
          exact h
        set G1 := Finset.univ.filter (fun x : F => 2 * r + 1 ≤ starCount A r T x) with hG1
        set G2 := nodes.biUnion (fun j => Finset.univ.filter
          (fun x : F => (rowE r v x).eval (a j) = 0)) with hG2
        set G3 := Finset.univ.filter (fun x : F => Rtab A r x (a i) ≠ Ktab A r x (a i)) with hG3
        have hsub : Finset.univ \ W ⊆ G1 ∪ G2 ∪ G3 := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          have hnP : ¬ (3 * r + 1 ≤ (Finset.univ.filter
                (fun j => Rtab A r x (a j) = Ktab A r x (a j))).card
              ∧ (∀ j ∈ nodes, (rowE r v x).eval (a j) ≠ 0)
              ∧ Rtab A r x (a i) = Ktab A r x (a i)) := fun hP =>
            hx.2 (by rw [hW, Finset.mem_filter]; exact ⟨Finset.mem_univ x, hP⟩)
          simp only [not_and_or] at hnP
          rcases hnP with h1 | h2 | h3
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            rw [hG1, Finset.mem_filter]
            exact ⟨Finset.mem_univ x, by have := hns x; omega⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            rw [hG2, Finset.mem_biUnion]
            simp only [not_forall, not_not, exists_prop] at h2
            obtain ⟨j, hj, hjz⟩ := h2
            exact ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hjz⟩⟩
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h3⟩)
        have hsdiffN : (Finset.univ \ W).card ≤ G1.card + G2.card + G3.card :=
          calc (Finset.univ \ W).card ≤ (G1 ∪ G2 ∪ G3).card := Finset.card_le_card hsub
            _ ≤ (G1 ∪ G2).card + G3.card := Finset.card_union_le _ _
            _ ≤ G1.card + G2.card + G3.card := by
                gcongr; exact Finset.card_union_le G1 G2
        have hWcard : (W.card : ℝ) + ((Finset.univ \ W).card : ℝ) = Fintype.card F := by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
          rw [Finset.card_univ] at h
          have : W.card + (Finset.univ \ W).card = Fintype.card F := by omega
          exact_mod_cast this
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hq' : (150 : ℝ) * r ^ 3 ≤ Fintype.card F := by exact_mod_cast hq
        have hr3 : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
        have hr23 : (r : ℝ) ^ 2 ≤ r ^ 3 := by
          rcases Nat.eq_zero_or_pos r with h | h
          · simp [h]
          · exact_mod_cast Nat.pow_le_pow_right h (by norm_num)
        -- `G1 ≤ |F|/2`.
        have hG1' : (G1.card : ℝ) ≤ (Fintype.card F : ℝ) / 2 := by
          have h := starCount_card_mul_le A r T (2 * r + 1) hTmis
          rw [hTcard] at h
          rw [hG1, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
          have h8 : 8 * ε * (↑(5 * r + 1) : ℝ) ≤ (↑(2 * r + 1) : ℝ) := by
            push_cast; nlinarith [hε, hr0]
          have hprod := mul_le_mul_of_nonneg_right h8 hcardF.le
          push_cast at h hprod ⊢
          nlinarith [h, hprod, (by positivity : (0:ℝ) < 2 * (r:ℝ) + 1)]
        -- `G3 ≤ |F|/5`.
        have hG3' : (G3.card : ℝ) ≤ (Fintype.card F : ℝ) / 5 := by
          rw [hG3, card_mismatch_eq A r (a i)]
          have hmis := hTmis (a i) (ha_mem i)
          rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5)]
          nlinarith [hmis, hε, hcardF]
        -- `G2 ≤ |F|/12`.
        have hG2' : (G2.card : ℝ) ≤ (Fintype.card F : ℝ) / 12 := by
          have hbu : G2.card ≤ ∑ j ∈ nodes, (Finset.univ.filter
              (fun x : F => (rowE r v x).eval (a j) = 0)).card := by
            rw [hG2]; exact Finset.card_biUnion_le
          have hper : ∀ j ∈ nodes, (Finset.univ.filter
              (fun x : F => (rowE r v x).eval (a j) = 0)).card ≤ (5 * r + 1) * r := by
            intro j hj
            have heq : (Finset.univ.filter (fun x : F => (rowE r v x).eval (a j) = 0))
                = Finset.univ.filter (fun x : F => (colE r v (a j)).eval x = 0) :=
              Finset.filter_congr (fun x _ => by rw [colE_eval])
            rw [heq]
            exact le_trans (card_eval_zero_le _ (hnodesE j hj)) (colE_natDegree_le r v (a j) hvdeg)
          have hnat : G2.card ≤ (r + 1) * ((5 * r + 1) * r) :=
            le_trans hbu (le_trans (Finset.sum_le_sum hper)
              (by rw [Finset.sum_const, hnodescard, smul_eq_mul]))
          have hcast : (G2.card : ℝ) ≤ (↑r + 1) * ((5 * ↑r + 1) * ↑r) := by exact_mod_cast hnat
          rw [le_div_iff₀ (by norm_num : (0:ℝ) < 12)]
          nlinarith [hcast, hq', hr3, hr23, hr0, hcardF]
        -- `|W| ≥ |F| - |F|/2 - |F|/12 - |F|/5 = 13|F|/60 > r`.
        have hsdiffR : ((Finset.univ \ W).card : ℝ) ≤ (G1.card : ℝ) + G2.card + G3.card := by
          exact_mod_cast hsdiffN
        rw [← @Nat.cast_lt ℝ]
        nlinarith [hWcard, hsdiffR, hG1', hG2', hG3', hq', hr3, hcardF]
      · intro x hx
        rw [hW, Finset.mem_filter] at hx
        obtain ⟨_, hgood, hEnice, hnonstar⟩ := hx
        rw [← eval_colRestr, ← eval_rowRestr,
          cleanRow_rowRestr_eq A r a ha_inj v hbw nodes hnodescard x hgood hEnice]
        exact hnonstar
    set B := Finset.univ.filter
      (fun x : F => rowRestr (nodes.image a) (colPoly A r) x ≠ rowPoly A r x) with hB
    have hBsub : B ⊆ Finset.univ.filter (fun x => 4 * r + 1 ≤ starCount A r T x) := by
      intro x hx
      rw [hB, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      rw [hstar x]
      exact badRow_starCount A r a ha_inj nodes hnodescard hcons x hx.2
    have hcardF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hBcard : (↑(4 * r + 1) : ℝ) * ↑B.card
        ≤ 4 * ε * ↑(5 * r + 1) * ↑(Fintype.card F) := by
      calc (↑(4 * r + 1) : ℝ) * ↑B.card
          ≤ (↑(4 * r + 1) : ℝ)
              * ↑(Finset.univ.filter (fun x => 4 * r + 1 ≤ starCount A r T x)).card := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact_mod_cast Finset.card_le_card hBsub
        _ ≤ 4 * ε * ↑T.card * ↑(Fintype.card F) :=
            starCount_card_mul_le A r T (4 * r + 1) hTmis
        _ = 4 * ε * ↑(5 * r + 1) * ↑(Fintype.card F) := by rw [hTcard]
    have hRG : dist2 (Rtab A r) (fun x y => MvPolynomial.eval ![x, y]
        (bivInterp (nodes.image a) (colPoly A r))) ≤ (↑B.card : ℝ) / ↑(Fintype.card F) := by
      have hmono : dist2 (Rtab A r) (fun x y => MvPolynomial.eval ![x, y]
          (bivInterp (nodes.image a) (colPoly A r)))
          ≤ eventProb (fun p : F × F => p.1 ∈ B) := by
        rw [dist2]
        refine eventProb_mono (fun p hp => ?_)
        rw [hB, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun hcontra => hp ?_⟩
        show (rowPoly A r p.1).eval p.2
          = MvPolynomial.eval ![p.1, p.2] (bivInterp (nodes.image a) (colPoly A r))
        rw [← hcontra, eval_rowRestr]
      have heq : eventProb (fun p : F × F => p.1 ∈ B) = (↑B.card : ℝ) / ↑(Fintype.card F) := by
        rw [eventProb_prod_eq_avg_left]
        have hne : (↑(Fintype.card F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have hinner : (fun y : F => eventProb (fun x : F => (x, y).1 ∈ B))
            = fun _ => (↑B.card : ℝ) / ↑(Fintype.card F) := by
          funext _; exact eventProb_mem_finset B
        rw [hinner]
        simp only [Probability.avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_div_cancel_left₀ _ hne]
      exact hmono.trans (le_of_eq heq)
    have hBfrac : (↑B.card : ℝ) / ↑(Fintype.card F) ≤ 5 * ε := by
      rw [div_le_iff₀ hcardF]
      have h4r1 : (0 : ℝ) < ↑(4 * r + 1) := by positivity
      refine le_of_mul_le_mul_left (le_trans hBcard ?_) h4r1
      have hεF : (0 : ℝ) ≤ ε * ↑(Fintype.card F) := mul_nonneg hε0 hcardF.le
      push_cast
      nlinarith [hεF, Nat.cast_nonneg (α := ℝ) r, hcardF]
    calc dist2 A (fun x y => MvPolynomial.eval ![x, y] (bivInterp (nodes.image a) (colPoly A r)))
        ≤ dist2 A (Rtab A r)
            + dist2 (Rtab A r) (fun x y => MvPolynomial.eval ![x, y]
                (bivInterp (nodes.image a) (colPoly A r))) := dist2_triangle _ _ _
      _ ≤ 6 * ε := by linarith [hR, hRG.trans hBfrac]

end

end
end PCP.ALMSS
