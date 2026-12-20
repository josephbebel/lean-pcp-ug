import Grassmann.EKL.Definitions
import Grassmann.EKL.Semantic.MatrixBridge
import Grassmann.EKL.Fourier
import Grassmann.EKL.Semantic.Parseval
import Grassmann.EKL.LevelDAssembly

/-!
# Ellis–Kindler–Lifshitz: rank-one Fourier analysis and small-set expansion

Source: D. Ellis, G. Kindler, N. Lifshitz, *An analogue of Bonami's lemma for functions on
spaces of linear maps, and 2-2 games*, STOC 2023.  Theorem numbers follow the arXiv version.

This module proves Fourier-spectrum facts about the
rank-one perturbation operator that the 4-to-1 hardness proof of Fei–Minzer–Wang, *On the Hardness
of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179), needs, in particular
`Grassmann.EKL.theorem69`, EKL's small-set expansion theorem for the shortcode graph, which TR26-179
Appendix D cites as Lemma D.5.

## Model of `L(V, W)`

EKL work with the space `𝓛(V, W)` of `𝔽_q`-linear maps between finite-dimensional `𝔽_q`-spaces.
We use the equivalent **matrix model** that both TR26-179 Appendix D and Minzer–Zheng, *Near optimal
alphabet-soundness tradeoff PCPs*, use: `Matrix (Fin n) (Fin m) K` is `𝓛(K^m, K^n)`, acting on
column vectors by `Matrix.mulVec`. So `V = K^m` (the source) and `W = K^n` (the target).

## Restrictions

EKL's restriction `f_{(V₁, W₁) → T}` fixes `f` on a coset of
`{A | A|_{V₁} = T|_{V₁} and A^* |_{W₁^⊥} = T^* |_{W₁^⊥}}`, where `V₁ ≤ V`, `W₁ ≤ W`.
In the matrix model this is exactly a **zoom-in/zoom-out** set
`{M | M * U = V and X * M = Y}` (Minzer–Zheng's language): the zoom-in `M * U = V` pins `M` on
the column span of `U` (a subspace of the source of dimension `≤ i`, the number of columns of
`U`), and the zoom-out `X * M = Y` pins `M` modulo the common kernel of the rows of `X`
(a subspace of the target of codimension `≤ j`, the number of rows of `X`).  Quantifying over
all `U` with `i` columns and all `X` with `j` rows, with `i + j ≤ d`, reproduces exactly EKL's
family of `d`-restrictions.  `Grassmann.EKL.Semantic.MatrixBridge` makes this identification
formal.
-/

noncomputable section

namespace Grassmann.EKL

open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ## 4. Small-set expansion in the shortcode graph (EKL §8.1) -/

/-- The rank-one matrices, i.e. the connection set of the shortcode graph on `Bil K n m`. -/
def rankOneSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n m : ℕ) :
    Finset (Bil K n m) :=
  Finset.univ.filter fun B => B.rank = 1

/-- The `{0,1}` indicator of a finite set of matrices. -/
def ind {n m : ℕ} (S : Finset (Bil K n m)) : Bil K n m → ℝ := fun A => if A ∈ S then 1 else 0

/-- `Pr_{A ∼ S, B of rank 1}[A + B ∈ S]`, the quantity bounded by `theorem69`. -/
def escapeProb {n m : ℕ} (S : Finset (Bil K n m)) : ℝ :=
  avgOn S fun A => avgOn (rankOneSet K n m) fun B => ind S (A + B)

/-- Every rank-one matrix is an outer product `v wᵀ`.  The proof is a pivot argument through the
column span; the number of such factorizations is `card_outerProduct_fibre_rank_one`. -/
theorem exists_outerProduct_of_rank_one {n m : ℕ} (B : Bil K n m)
    (hB : B.rank = 1) :
    ∃ v : Fin n → K, ∃ w : Fin m → K, Matrix.vecMulVec v w = B := by
  classical
  have hB0 : B ≠ 0 := by
    intro h
    have hz : B.rank = 0 := by rw [h, Matrix.rank_zero]
    omega
  obtain ⟨i₀, j₀, hij⟩ : ∃ i : Fin n, ∃ j : Fin m, B i j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hB0
    ext i j
    exact h i j
  have hcol : B.col j₀ ≠ 0 := by
    intro h
    apply hij
    exact congrFun h i₀
  let C : Submodule K (Fin n → K) := Submodule.span K (Set.range B.col)
  let S : Submodule K (Fin n → K) := K ∙ B.col j₀
  have hCdim : Module.finrank K C = 1 := by
    dsimp [C]
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact hB
  have hSle : S ≤ C := by
    rw [show S = Submodule.span K ({B.col j₀} : Set (Fin n → K)) by rfl]
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨rfl⟩ := hx
    exact Submodule.subset_span ⟨j₀, rfl⟩
  have hSdim : Module.finrank K S = 1 := by
    dsimp [S]
    exact finrank_span_singleton hcol
  have hSC : S = C :=
    Submodule.eq_of_le_of_finrank_eq hSle (hSdim.trans hCdim.symm)
  have hcoeff : ∀ j : Fin m, ∃ c : K, c • B.col j₀ = B.col j := by
    intro j
    have hjC : B.col j ∈ C := Submodule.subset_span ⟨j, rfl⟩
    have hjS : B.col j ∈ S := hSC.symm ▸ hjC
    exact Submodule.mem_span_singleton.mp hjS
  choose w hw using hcoeff
  refine ⟨B.col j₀, w, ?_⟩
  ext i j
  have hij' := congrFun (hw j) i
  change B i j₀ * w j = B i j
  simpa [smul_eq_mul, mul_comm] using hij'

theorem card_vecMulVec_fibre_rank_one {n m : ℕ} (B : Bil K n m)
    (hB : B.rank = 1) :
    Fintype.card {p : (Fin n → K) × (Fin m → K) //
      Matrix.vecMulVec p.1 p.2 = B} = Fintype.card K - 1 := by
  classical
  obtain ⟨v₀, w₀, hw₀⟩ := exists_outerProduct_of_rank_one B hB
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, Matrix.rank_zero] at hB
    omega
  obtain ⟨i₀, j₀, hij⟩ : ∃ i : Fin n, ∃ j : Fin m, B i j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hB0
    ext i j
    exact h i j
  have hbase : v₀ i₀ * w₀ j₀ ≠ 0 := by
    have hentry := congrArg (fun M => M i₀ j₀) hw₀
    change Matrix.vecMulVec v₀ w₀ i₀ j₀ ≠ 0
    rw [hentry]
    exact hij
  have hv₀ : v₀ i₀ ≠ 0 := (mul_ne_zero_iff.mp hbase).1
  have hw₀' : w₀ j₀ ≠ 0 := (mul_ne_zero_iff.mp hbase).2
  let T := {t : K // t ≠ 0}
  let F := {p : (Fin n → K) × (Fin m → K) //
    Matrix.vecMulVec p.1 p.2 = B}
  let scale : T → K := fun t => t.1 / v₀ i₀
  let φ : T → F := fun t =>
    ⟨(fun i => scale t * v₀ i, fun j => (scale t)⁻¹ * w₀ j), by
      ext i j
      simp only [Matrix.vecMulVec_apply]
      field_simp [hv₀, T, scale, t.2]
      simpa [Matrix.vecMulVec_apply] using congrArg (fun M => M i j) hw₀⟩
  have hφinj : Function.Injective φ := by
    intro t u htu
    have hfirst := congrArg (fun p : F => p.1.1 i₀) htu
    dsimp [φ, scale] at hfirst
    field_simp [hv₀] at hfirst
    exact Subtype.ext hfirst
  have hφsurj : Function.Surjective φ := by
    intro p
    have hp := p.2
    have hpi0 : p.1.1 i₀ ≠ 0 := by
      intro hz
      apply hij
      rw [← hp]
      simp [Matrix.vecMulVec_apply, hz]
    let t : T := ⟨p.1.1 i₀, hpi0⟩
    have hp2j0 : p.1.2 j₀ ≠ 0 := by
      intro hz
      apply hij
      rw [← hp]
      simp [Matrix.vecMulVec_apply, hz]
    refine ⟨t, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · funext i
      have hi := congrArg (fun M => M i j₀) hp
      have hi₀ := congrArg (fun M => M i₀ j₀) hp
      have hi' := congrArg (fun M => M i j₀) hw₀
      have hi₀' := congrArg (fun M => M i₀ j₀) hw₀
      dsimp [φ, t, scale]
      simp only [Matrix.vecMulVec_apply] at hi hi₀ hi' hi₀'
      field_simp [hv₀, hw₀', hpi0]
      apply mul_right_cancel₀ hw₀'
      calc
        (p.1.1 i₀ * v₀ i) * w₀ j₀ =
            p.1.1 i₀ * (v₀ i * w₀ j₀) := by ring
        _ = p.1.1 i₀ * B i j₀ := by rw [hi']
        _ = p.1.1 i₀ * (p.1.1 i * p.1.2 j₀) := by rw [hi]
        _ = p.1.1 i * (p.1.1 i₀ * p.1.2 j₀) := by ring
        _ = p.1.1 i * B i₀ j₀ := by rw [hi₀]
        _ = p.1.1 i * (v₀ i₀ * w₀ j₀) := by rw [hi₀']
        _ = (v₀ i₀ * p.1.1 i) * w₀ j₀ := by ring
    · funext j
      have hj := congrArg (fun M => M i₀ j) hp
      have hj₀ := congrArg (fun M => M i₀ j₀) hp
      have hj' := congrArg (fun M => M i₀ j) hw₀
      have hj₀' := congrArg (fun M => M i₀ j₀) hw₀
      dsimp [φ, t, scale]
      simp only [Matrix.vecMulVec_apply] at hj hj₀ hj' hj₀'
      field_simp [hv₀, hw₀', hpi0]
      rw [hj]
      exact hj'
  rw [← Fintype.card_congr (Equiv.ofBijective φ ⟨hφinj, hφsurj⟩)]
  simp [T]

theorem card_outerProduct_fibre_rank_one {n m : ℕ} (B : Bil K n m)
    (hB : B.rank = 1) :
    Fintype.card {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
      p.1 * p.2 = B} = Fintype.card K - 1 := by
  classical
  let eCol : (Fin n → K) ≃ Matrix (Fin n) (Fin 1) K :=
    { toFun := fun v i _ => v i
      invFun := fun Y i => Y i 0
      left_inv := by intro v; funext i; rfl
      right_inv := by
        intro Y; ext i j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl }
  let eRow : (Fin m → K) ≃ Matrix (Fin 1) (Fin m) K :=
    { toFun := fun w _ j => w j
      invFun := fun Y j => Y 0 j
      left_inv := by intro w; funext j; rfl
      right_inv := by
        intro Y; ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl }
  let ep := eCol.prodCongr eRow
  have heprod : ∀ p : (Fin n → K) × (Fin m → K),
      (ep p).1 * (ep p).2 = Matrix.vecMulVec p.1 p.2 := by
    intro p
    ext i j
    simp [ep, eCol, eRow, Matrix.mul_apply]
    rfl
  let ef : {p : (Fin n → K) × (Fin m → K) //
      Matrix.vecMulVec p.1 p.2 = B} ≃
      {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
        p.1 * p.2 = B} := Equiv.subtypeEquiv ep (fun p => by
    change (Matrix.vecMulVec p.1 p.2 = B) ↔ (ep p).1 * (ep p).2 = B
    rw [heprod p]
    )
  rw [← Fintype.card_congr ef]
  exact card_vecMulVec_fibre_rank_one B hB

/-- The pairs `(Y₁, Y₂)` of a column and a row vector whose outer product `Y₁ * Y₂` is zero. -/
def outerProductZeroSet (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n m : ℕ) : Finset (Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K) :=
  (Finset.univ.product Finset.univ).filter fun p => p.1 * p.2 = 0

/-- Partition of the outer-product sum `∑_{Y₁, Y₂} 1_S(A + Y₁ Y₂)` by the value of the product:
the zero fibre contributes `|outerProductZeroSet| · 1_S(A)`, and each rank-one matrix `B` has
exactly `q - 1` factorizations (`card_outerProduct_fibre_rank_one`). -/
theorem outerProduct_partition_indicator {n m : ℕ} (S : Finset (Bil K n m))
    (A : Bil K n m) :
    (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
      ind S (A + Y₁ * Y₂)) =
      (outerProductZeroSet K n m).card * ind S A +
        (Fintype.card K - 1) *
          (∑ B ∈ rankOneSet K n m, ind S (A + B)) := by
  classical
  let g : (Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K) → Bil K n m :=
    fun p => p.1 * p.2
  have hrankle : ∀ p, (g p).rank ≤ 1 := by
    intro p
    exact (Matrix.rank_mul_le_left p.1 p.2).trans (by
      have h := Matrix.rank_le_card_width p.1
      simpa using h)
  have hrankzero : ∀ M : Bil K n m, M.rank = 0 → M = 0 := by
    intro M h
    have hs : Module.finrank K (Submodule.span K (Set.range M.col)) = 0 := by
      rw [Matrix.finrank_span_range_col]
      exact h
    have hbot : Submodule.span K (Set.range M.col) = ⊥ :=
      Submodule.finrank_eq_zero.mp hs
    ext i j
    have hi : M.col j ∈ (⊥ : Submodule K (Fin n → K)) := by
      rw [← hbot]
      exact Submodule.subset_span ⟨j, rfl⟩
    simpa using congrFun (show M.col j = 0 by simpa using hi) i
  have hfiber : ∀ B : Bil K n m,
      (∑ p : {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
        g p = B}, ind S (A + B)) =
      if B = 0 then (outerProductZeroSet K n m).card * ind S A
      else if B.rank = 1 then (Fintype.card K - 1) * ind S (A + B)
      else 0 := by
    intro B
    by_cases hB0 : B = 0
    · subst B
      have hzeroCard :
          Fintype.card {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
            g p = 0} = (outerProductZeroSet K n m).card := by
        simpa [outerProductZeroSet, g] using
          (Fintype.card_subtype (p := fun p :
            Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K => p.1 * p.2 = 0))
      simp only [if_true]
      rw [Finset.sum_const, nsmul_eq_mul, add_zero]
      change (Fintype.card {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
        g p = 0} : ℝ) * ind S A = _
      rw [hzeroCard]
    · by_cases hB1 : B.rank = 1
      · have hcard := card_outerProduct_fibre_rank_one B hB1
        simp only [if_neg hB0, if_pos hB1]
        rw [Finset.sum_const, nsmul_eq_mul]
        change (Fintype.card {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
          g p = B} : ℝ) * ind S (A + B) = _
        have hc : (Fintype.card {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
            g p = B} : ℝ) = ((Fintype.card K - 1 : ℕ) : ℝ) := by
          dsimp [g]
          exact_mod_cast hcard
        rw [hc]
        have hq : 1 ≤ Fintype.card K :=
          Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero)
        rw [Nat.cast_sub hq]
        norm_num
      · simp only [if_neg hB0, if_neg hB1]
        have hempty : IsEmpty {p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K //
            g p = B} := by
          exact ⟨fun p => by
            have hle := hrankle p.1
            rw [p.2] at hle
            have hpos : 0 < B.rank := by
              by_contra hz
              have hz' : B.rank = 0 := by omega
              exact hB0 (hrankzero B hz')
            omega⟩
        exact Finset.sum_eq_zero (fun p hp => isEmptyElim p)
  calc
    (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
        ind S (A + Y₁ * Y₂)) =
        ∑ p : Matrix (Fin n) (Fin 1) K × Matrix (Fin 1) (Fin m) K,
      ind S (A + g p) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ B : Bil K n m, ∑ p : {p : Matrix (Fin n) (Fin 1) K ×
        Matrix (Fin 1) (Fin m) K // g p = B}, ind S (A + B) := by
      rw [Fintype.sum_fiberwise' g (fun B => ind S (A + B))]
    _ = ∑ B : Bil K n m,
        (if B = 0 then (outerProductZeroSet K n m).card * ind S A
        else if B.rank = 1 then (Fintype.card K - 1) * ind S (A + B)
        else 0) := by
      apply Fintype.sum_congr
      intro B
      exact hfiber B
    _ = _ := by
      let z : ℝ := (outerProductZeroSet K n m).card * ind S A
      let c : ℝ := Fintype.card K - 1
      let hfun : Bil K n m → ℝ := fun B => ind S (A + B)
      have hsplit :
          (∑ B : Bil K n m,
            (if B = 0 then z else if B.rank = 1 then c * hfun B else 0)) =
            (∑ B : Bil K n m, (if B = 0 then z else 0)) +
              (∑ B : Bil K n m,
                (if B = 0 then 0 else if B.rank = 1 then c * hfun B else 0)) := by
        rw [← Finset.sum_add_distrib]
        apply Fintype.sum_congr
        intro B
        by_cases h0 : B = 0 <;> by_cases h1 : B.rank = 1 <;>
          simp [h0, h1] <;> ring
      rw [hsplit]
      rw [show (∑ B : Bil K n m, (if B = 0 then z else 0)) = z by
        exact Fintype.sum_ite_eq' (0 : Bil K n m) (fun _ => z)]
      have hsplit2 :
          (∑ B : Bil K n m,
            (if B = 0 then 0 else if B.rank = 1 then c * hfun B else 0)) =
            ∑ B : Bil K n m, (if B.rank = 1 then c * hfun B else 0) := by
        apply Fintype.sum_congr
        intro B
        by_cases h0 : B = 0
        · subst B
          simp [Matrix.rank_zero]
        · simp [h0]
      rw [hsplit2]
      have hfactor :
          (∑ B : Bil K n m, (if B.rank = 1 then c * hfun B else 0)) =
            c * (∑ B : Bil K n m, (if B.rank = 1 then hfun B else 0)) := by
        calc
          _ = ∑ B : Bil K n m, c * (if B.rank = 1 then hfun B else 0) := by
            apply Fintype.sum_congr
            intro B
            by_cases h1 : B.rank = 1 <;> simp [h1]
          _ = _ := by rw [Finset.mul_sum]
      rw [hfactor]
      have hrankSum :
          (∑ B : Bil K n m, (if B.rank = 1 then hfun B else 0)) =
            ∑ B ∈ rankOneSet K n m, hfun B := by
        rw [show rankOneSet K n m =
          Finset.univ.filter (fun B : Bil K n m => B.rank = 1) by rfl]
        rw [Finset.sum_filter]
      rw [hrankSum]

/-- The cardinality identity `q^n q^m = |outerProductZeroSet| + (q - 1) |rank-one matrices|`,
obtained from `outerProduct_partition_indicator` for the constant function one. -/
theorem outerProduct_card_partition {n m : ℕ} :
    Fintype.card (Matrix (Fin n) (Fin 1) K) *
        Fintype.card (Matrix (Fin 1) (Fin m) K) =
      (outerProductZeroSet K n m).card +
        (Fintype.card K - 1) * (rankOneSet K n m).card := by
  have h := outerProduct_partition_indicator (K := K) (n := n) (m := m)
    (S := (Finset.univ : Finset (Bil K n m))) (A := 0)
  have hq : 1 ≤ Fintype.card K :=
    Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero)
  have hreal :
      (Fintype.card (Matrix (Fin n) (Fin 1) K) : ℝ) *
          Fintype.card (Matrix (Fin 1) (Fin m) K) =
        (outerProductZeroSet K n m).card +
          ((Fintype.card K : ℝ) - 1) * (rankOneSet K n m).card := by
    simpa [ind, Finset.sum_const, nsmul_eq_mul, add_zero, hq] using h
  exact_mod_cast hreal

/-- **TR26-179, Definition D.4**: the rank-`≤ 1` perturbation operator,
`(Pf)(X) = 𝔼_{Y₁, Y₂} f(X + Y₁ Y₂)` over a uniform column vector `Y₁` and row vector `Y₂`. -/
def rankOnePerturb {n l : ℕ} (f : Bil K n l → ℝ) (X : Bil K n l) : ℝ :=
  avgOn (Finset.univ : Finset (Matrix (Fin n) (Fin 1) K)) fun Y₁ =>
    avgOn (Finset.univ : Finset (Matrix (Fin 1) (Fin l) K)) fun Y₂ => f (X + Y₁ * Y₂)

theorem escapeProb_le_rankOnePerturb_indicator {n m : ℕ}
    (S : Finset (Bil K n m)) (hS : S.Nonempty) :
    escapeProb S ≤ avgOn S (fun A => rankOnePerturb (ind S) A) := by
  classical
  by_cases hR : (rankOneSet K n m).Nonempty
  · have hRpos : (0 : ℝ) < (rankOneSet K n m).card := by
      exact_mod_cast hR.card_pos
    have hNpos : (0 : ℝ) <
        Fintype.card (Matrix (Fin n) (Fin 1) K) *
          Fintype.card (Matrix (Fin 1) (Fin m) K) := by positivity
    have hpoint : ∀ A ∈ S,
        avgOn (rankOneSet K n m) (fun B => ind S (A + B)) ≤
          rankOnePerturb (ind S) A := by
      intro A hA
      let R : ℝ := (rankOneSet K n m).card
      let Z : ℝ := (outerProductZeroSet K n m).card
      let c : ℝ := Fintype.card K - 1
      let N : ℝ := Fintype.card (Matrix (Fin n) (Fin 1) K) *
        Fintype.card (Matrix (Fin 1) (Fin m) K)
      have hRA : (∑ B ∈ rankOneSet K n m, ind S (A + B)) ≤ R := by
        calc
          (∑ B ∈ rankOneSet K n m, ind S (A + B)) ≤
              ∑ _B ∈ rankOneSet K n m, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro B hB
            simp only [ind]
            split_ifs <;> norm_num
          _ = R := by simp [R]
      have hAone : ind S A = 1 := by simp [ind, hA]
      have hpart := outerProduct_partition_indicator S A
      have hcard := outerProduct_card_partition (K := K) (n := n) (m := m)
      have hZ : (0 : ℝ) ≤ Z := by positivity
      have hN : N = Z + c * R := by
        dsimp [N, Z, c, R]
        have hq : 1 ≤ Fintype.card K := by
          exact Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero)
        have hc : ((Fintype.card K - 1 : ℕ) : ℝ) =
            (Fintype.card K : ℝ) - 1 := by
          rw [Nat.cast_sub hq]
          norm_num
        have hcardR :
            (Fintype.card (Matrix (Fin n) (Fin 1) K) : ℝ) *
                Fintype.card (Matrix (Fin 1) (Fin m) K) =
              (outerProductZeroSet K n m).card +
                ((Fintype.card K - 1 : ℕ) : ℝ) *
                  (rankOneSet K n m).card := by
          exact_mod_cast hcard
        rw [hc] at hcardR
        exact hcardR
      have hsum : (∑ Y₁ : Matrix (Fin n) (Fin 1) K,
          ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
            ind S (A + Y₁ * Y₂)) = Z + c *
              (∑ B ∈ rankOneSet K n m, ind S (A + B)) := by
        rw [hpart, hAone]
        norm_num [Z, c]
      have havg :
          avgOn (Finset.univ : Finset (Matrix (Fin n) (Fin 1) K))
              (fun Y₁ => avgOn (Finset.univ : Finset (Matrix (Fin 1) (Fin m) K))
                (fun Y₂ => ind S (A + Y₁ * Y₂))) =
            (∑ Y₁ : Matrix (Fin n) (Fin 1) K,
              ∑ Y₂ : Matrix (Fin 1) (Fin m) K, ind S (A + Y₁ * Y₂)) /
            (Fintype.card (Matrix (Fin n) (Fin 1) K) *
                Fintype.card (Matrix (Fin 1) (Fin m) K)) := by
        unfold avgOn
        rw [Finset.sum_div]
        rw [Finset.sum_div]
        simp only [Finset.card_univ]
        field_simp
      change avgOn (rankOneSet K n m) (fun B => ind S (A + B)) ≤
        avgOn (Finset.univ : Finset (Matrix (Fin n) (Fin 1) K))
          (fun Y₁ => avgOn (Finset.univ : Finset (Matrix (Fin 1) (Fin m) K))
            (fun Y₂ => ind S (A + Y₁ * Y₂)))
      rw [havg, hsum]
      unfold avgOn
      change (∑ B ∈ rankOneSet K n m, ind S (A + B)) / R ≤
        (Z + c * (∑ B ∈ rankOneSet K n m, ind S (A + B))) / N
      rw [hN]
      have hZR : (0 : ℝ) < Z + c * R := by
        rw [← hN]
        exact hNpos
      apply (div_le_div_iff₀ hRpos hZR).2
      dsimp [R]
      have hmul := mul_le_mul_of_nonneg_left hRA hZ
      nlinarith
    unfold escapeProb avgOn
    apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < S.card)).2
    exact Finset.sum_le_sum hpoint
  · have hzero : rankOneSet K n m = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    simp [escapeProb, avgOn, hzero]
    change 0 ≤ avgOn S (fun A => rankOnePerturb (ind S) A)
    unfold avgOn rankOnePerturb
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro A hA
      apply div_nonneg
      · apply Finset.sum_nonneg
        intro Y₁ hY₁
        unfold avgOn
        apply div_nonneg
        · apply Finset.sum_nonneg
          intro Y₂ hY₂
          simp only [ind]
          split_ifs <;> norm_num
        · positivity
      · positivity
    · positivity

/-! ## 5. The TR26-179 Appendix D interface -/

section TR26179

/-- `⟨f, g⟩ = 𝔼_X[f(X) g(X)]` for real functions on the bilinear scheme. -/
def innerAvg {n l : ℕ} (f g : Bil K n l → ℝ) : ℝ := avgOn Finset.univ fun X => f X * g X

/-- The elementary character sum `∑_x ψ(a x)`, which is `q` for `a = 0` and `0` otherwise.  For
`a ≠ 0`, multiplication by `a` permutes the field. -/
lemma sum_addChar_mul (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (a : K) :
    ∑ x : K, ψ (a * x) = if a = 0 then (Fintype.card K : ℂ) else 0 := by
  have hψ0 : ψ ≠ 0 := by
    intro h
    apply hψ
    rw [h]
    ext x
    simp
  by_cases ha : a = 0
  · simp [ha]
  · rw [show (∑ x : K, ψ (a * x)) = ∑ x : K, ψ x by
      exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (by intro x; rfl)]
    rw [AddChar.sum_eq_ite]
    simp only [hψ0, ite_false, ha]

lemma sum_addChar_dotProduct (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (k : ℕ) (a : Fin k → K) :
    (∑ x : Fin k → K, ψ (∑ i, a i * x i)) =
      if a = 0 then (Fintype.card K : ℂ) ^ k else 0 := by
  let L : (Fin k → K) →+ K :=
    { toFun := fun x => ∑ i, a i * x i
      map_zero' := by simp
      map_add' := by
        intro x y
        change (∑ i, a i * (x i + y i)) = _
        simp [mul_add, Finset.sum_add_distrib] }
  let φ : AddChar (Fin k → K) ℂ :=
    { toFun := fun x => ψ (L x)
      map_zero_eq_one' := by simp [L]
      map_add_eq_mul' := by
        intro x y
        rw [L.map_add, AddChar.map_add_eq_mul] }
  have hφ0 : φ = 0 ↔ a = 0 := by
    constructor
    · intro h
      funext i
      by_contra hi
      obtain ⟨t, ht⟩ := (AddChar.ne_one_iff.mp hψ)
      let x : Fin k → K := Pi.single i (t / a i)
      have hsum : L x = t := by
        change ∑ j, a j * x j = t
        rw [Finset.sum_eq_single i]
        · change a i * (Pi.single i (t / a i) : Fin k → K) i = t
          simp only [Pi.single_eq_same]
          rw [← mul_div_assoc, mul_div_cancel_left₀ t hi]
        · intro b hb hbi
          change a b * (Pi.single i (t / a i) : Fin k → K) b = 0
          rw [Pi.single_eq_of_ne hbi]
          simp
        · simp
      have hx := congrArg (fun g : AddChar (Fin k → K) ℂ => g x) h
      simp [φ, hsum] at hx
      exact ht hx
    · intro ha
      subst a
      ext x
      simp [φ, L]
  rw [show (∑ x : Fin k → K, ψ (∑ i, a i * x i)) = ∑ x : Fin k → K, φ x by rfl]
  rw [AddChar.sum_eq_ite]
  simp [hφ0]

omit [Fintype K] [DecidableEq K] in
lemma bilPairing_outerProduct (S : Bil K n l)
    (Y₁ : Matrix (Fin n) (Fin 1) K) (Y₂ : Matrix (Fin 1) (Fin l) K) :
    bilPairing S (Y₁ * Y₂) =
      ∑ i : Fin n, ∑ j : Fin l, S i j * Y₁ i 0 * Y₂ 0 j := by
  simp [bilPairing, Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

omit [DecidableEq K] in
lemma card_kernel_mulVec (S : Bil K n l) :
    Nat.card (LinearMap.ker S.mulVecLin) = (Fintype.card K) ^ (l - S.rank) := by
  letI : Fintype (LinearMap.ker S.mulVecLin) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  rw [Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker S.mulVecLin)]
  congr 1
  have h := S.mulVecLin.finrank_range_add_finrank_ker
  change Module.finrank K (LinearMap.range S.mulVecLin) + Module.finrank K (LinearMap.ker S.mulVecLin) =
    Module.finrank K (Fin l → K) at h
  rw [Matrix.finrank_range_mulVecLin] at h
  simp only [Module.finrank_pi, Fintype.card_fin] at h
  omega

/-- The spectrum of `rankOnePerturb`: the character `u_S` is an eigenfunction with eigenvalue
exactly `q^{-rank S}`.

This is the rank-at-most-one spectrum used by TR26-179.  The exact-rank-one walk has a
dimension-dependent eigenvalue, so its printed formula is not used as a black box here. -/
theorem rankOnePerturb_bilChar {n l : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (S X : Bil K n l) :
    (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin l) K,
      bilChar ψ S (X + Y₁ * Y₂)) =
      (Fintype.card K : ℂ) ^ (n + l - S.rank) * bilChar ψ S X := by
  classical
  let eCol : (Fin n → K) ≃ Matrix (Fin n) (Fin 1) K :=
    { toFun := fun v i _ => v i
      invFun := fun Y i => Y i 0
      left_inv := by intro v; funext i; rfl
      right_inv := by
        intro Y; ext i j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl }
  let eRow : (Fin l → K) ≃ Matrix (Fin 1) (Fin l) K :=
    { toFun := fun v _ j => v j
      invFun := fun Y j => Y 0 j
      left_inv := by intro v; funext j; rfl
      right_inv := by
        intro Y; ext i j
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl }
  rw [show (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin l) K,
      bilChar ψ S (X + Y₁ * Y₂)) =
      ∑ v₁ : Fin n → K, ∑ Y₂ : Matrix (Fin 1) (Fin l) K,
        bilChar ψ S (X + eCol v₁ * Y₂) by
    exact (Fintype.sum_equiv eCol
      (fun v₁ => ∑ Y₂ : Matrix (Fin 1) (Fin l) K,
        bilChar ψ S (X + eCol v₁ * Y₂))
      (fun Y₁ => ∑ Y₂ : Matrix (Fin 1) (Fin l) K,
        bilChar ψ S (X + Y₁ * Y₂)) (by intro v₁; rfl)).symm]
  rw [show (∑ v₁ : Fin n → K, ∑ Y₂ : Matrix (Fin 1) (Fin l) K,
      bilChar ψ S (X + eCol v₁ * Y₂)) =
      ∑ v₁ : Fin n → K, ∑ v₂ : Fin l → K,
        bilChar ψ S (X + eCol v₁ * eRow v₂) by
    apply Finset.sum_congr rfl
    intro v₁ hv₁
    exact (Fintype.sum_equiv eRow
      (fun v₂ => bilChar ψ S (X + eCol v₁ * eRow v₂))
      (fun Y₂ => bilChar ψ S (X + eCol v₁ * Y₂)) (by intro v₂; rfl)).symm]
  have hpair : ∀ (v₁ : Fin n → K) (v₂ : Fin l → K),
      bilPairing S (X + eCol v₁ * eRow v₂) =
        bilPairing S X + ∑ i, (S.mulVec v₂) i * v₁ i := by
    intro v₁ v₂
    rw [bilPairing, Matrix.mul_add, Matrix.trace_add]
    have ho : (S.transpose * (eCol v₁ * eRow v₂)).trace =
        ∑ i, ∑ j, S i j * (eCol v₁) i 0 * (eRow v₂) 0 j := by
      change bilPairing S (eCol v₁ * eRow v₂) = _
      exact bilPairing_outerProduct S _ _
    rw [ho]
    simp only [bilPairing]
    congr 1
    change (∑ i : Fin n, ∑ j : Fin l, S i j * v₁ i * v₂ j) =
      ∑ i : Fin n, (∑ j : Fin l, S i j * v₂ j) * v₁ i
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [bilChar]
  simp_rw [hpair]
  simp_rw [AddChar.map_add_eq_mul]
  -- Sum the character over x first: orthogonality gives q^n when S.mulVec y = 0
  -- and zero otherwise. The remaining kernel has cardinality q^{l - rank S}.
  rw [Finset.sum_comm]
  have hinner (y : Fin l → K) :
      (∑ x : Fin n → K, ψ (bilPairing S X) *
        ψ (∑ i, (S.mulVec y) i * x i)) =
        ψ (bilPairing S X) *
          (if S.mulVec y = 0 then (Fintype.card K : ℂ) ^ n else 0) := by
    rw [← Finset.mul_sum, sum_addChar_dotProduct ψ hψ n]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  letI : Fintype (LinearMap.ker S.mulVecLin) := Fintype.ofFinite _
  rw [← Fintype.card_subtype (p := fun y : Fin l → K => S.mulVec y = 0)]
  rw [show Fintype.card {y : Fin l → K // S.mulVec y = 0} =
      Fintype.card (LinearMap.ker S.mulVecLin) by
    let e : {y : Fin l → K // S.mulVec y = 0} ≃ LinearMap.ker S.mulVecLin :=
      { toFun := fun y => ⟨y.1, y.2⟩
        invFun := fun y => ⟨y.1, y.2⟩
        left_inv := by intro y; rfl
        right_inv := by intro y; rfl }
    exact Fintype.card_congr e]
  rw [← Nat.card_eq_fintype_card, card_kernel_mulVec]
  norm_num only [Nat.cast_pow]
  rw [← pow_add]
  have hrank : S.rank ≤ l := by simpa using S.rank_le_card_width
  have he : l - S.rank + n = n + l - S.rank := by omega
  rw [he]
  ring

/-- The Fourier expansion of the rank-at-most-one outer-product average: the frequency `S` is
scaled by `q^{-rank S}`. -/
theorem rankOnePerturb_fourier_expansion {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (F : Bil K n m → ℂ) (X : Bil K n m) :
    (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
      F (X + Y₁ * Y₂)) / (Fintype.card K : ℂ) ^ (n + m) =
      ∑ S : Bil K n m,
        fourierCoeff ψ F S * (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) * bilChar ψ S X := by
  classical
  letI : Finite ((Fin m → K) →ₗ[K] (Fin n → K)) :=
    Finite.of_injective (fun f : (Fin m → K) →ₗ[K] (Fin n → K) =>
      (f : (Fin m → K) → (Fin n → K))) DFunLike.coe_injective
  letI : Fintype ((Fin m → K) →ₗ[K] (Fin n → K)) := Fintype.ofFinite _
  letI : Finite ((Fin n → K) →ₗ[K] (Fin m → K)) :=
    Finite.of_injective (fun f : (Fin n → K) →ₗ[K] (Fin m → K) =>
      (f : (Fin n → K) → (Fin m → K))) DFunLike.coe_injective
  letI : Fintype ((Fin n → K) →ₗ[K] (Fin m → K)) := Fintype.ofFinite _
  have hinv (Z : Bil K n m) :
      F Z = ∑ S : Bil K n m, fourierCoeff ψ F S * bilChar ψ S Z := by
    let G : ((Fin m → K) →ₗ[K] (Fin n → K)) → ℂ :=
      fun L => F (LinearMap.toMatrix' L)
    let b := traceCharBasis (K := K) (V := (Fin m → K)) (W := (Fin n → K)) ψ hψ
    have hrepr := congrFun (b.sum_repr G) Z.toLin'
    have hcoeff (S : Bil K n m) :
        b.repr G (matrix_frequency_equiv S) = fourierCoeff ψ F S := by
      exact matrix_semanticCoeff_eq_fourierCoeff ψ hψ F S
    rw [← Equiv.sum_comp matrix_frequency_equiv] at hrepr
    simp_rw [hcoeff] at hrepr
    simp only [G, b, traceCharBasis_apply, smul_eq_mul] at hrepr
    rw [LinearMap.toMatrix'_toLin'] at hrepr
    have h2 (S : Bil K n m) : traceChar ψ (matrix_frequency_equiv S) (Matrix.mulVecLin Z) =
        bilChar ψ S Z := by
      rw [← Matrix.toLin'_apply']
      exact matrix_traceChar_eq_bilChar ψ S Z
    simpa [G, b, traceCharBasis_apply, h2] using hrepr.symm
  have hnum :
      (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
        F (X + Y₁ * Y₂)) =
      ∑ S : Bil K n m, fourierCoeff ψ F S *
        (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
          bilChar ψ S (X + Y₁ * Y₂)) := by
    simp_rw [hinv]
    have hswap (Y₁ : Matrix (Fin n) (Fin 1) K) :
        (∑ Y₂ : Matrix (Fin 1) (Fin m) K, ∑ S : Bil K n m,
          fourierCoeff ψ F S * bilChar ψ S (X + Y₁ * Y₂)) =
        ∑ S : Bil K n m, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
          fourierCoeff ψ F S * bilChar ψ S (X + Y₁ * Y₂) := by
      rw [Finset.sum_comm]
    simp_rw [hswap]
    have hswap' :
        (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ S : Bil K n m, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
          fourierCoeff ψ F S * bilChar ψ S (X + Y₁ * Y₂)) =
        ∑ S : Bil K n m, ∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
          fourierCoeff ψ F S * bilChar ψ S (X + Y₁ * Y₂) := by
      rw [Finset.sum_comm]
    rw [hswap']
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Y₁ hY₁
    rw [Finset.mul_sum]
  rw [hnum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S hS
  rw [rankOnePerturb_bilChar ψ hψ S X]
  have hq : (Fintype.card K : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  have hpow :
      ((Fintype.card K : ℂ) ^ (n + m - S.rank)) /
        (Fintype.card K : ℂ) ^ (n+m) =
      (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) := by
    rw [← zpow_natCast (Fintype.card K : ℂ) (n + m - S.rank)]
    rw [← zpow_natCast (Fintype.card K : ℂ) (n+m)]
    rw [← zpow_sub₀ hq]
    congr 1
    have hn : S.rank ≤ n := by
      simpa [Fintype.card_fin] using S.rank_le_card_height
    omega
  calc
    fourierCoeff ψ F S *
        ((Fintype.card K : ℂ) ^ (n + m - S.rank) * bilChar ψ S X) /
        (Fintype.card K : ℂ) ^ (n+m) =
      fourierCoeff ψ F S *
        (((Fintype.card K : ℂ) ^ (n + m - S.rank)) /
          (Fintype.card K : ℂ) ^ (n+m)) * bilChar ψ S X := by ring
    _ = fourierCoeff ψ F S *
        ((Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) * bilChar ψ S X) := by
      rw [hpow]
      ring
    _ = fourierCoeff ψ F S * (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) * bilChar ψ S X := by ring

/-- The quadratic form `⟨F, PF⟩` of the outer-product average is diagonal in the character basis,
with weight `q^{-rank S}` on `|F̂(S)|²`. -/
theorem rankOnePerturb_fourier_quadratic {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (F : Bil K n m → ℂ) :
    cavg (fun X => F X * star
      ((∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
        F (X + Y₁ * Y₂)) / (Fintype.card K : ℂ) ^ (n + m))) =
      ∑ S : Bil K n m,
        (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) *
          (fourierCoeff ψ F S * star (fourierCoeff ψ F S)) := by
  classical
  letI : Finite ((Fin m → K) →ₗ[K] (Fin n → K)) :=
    Finite.of_injective (fun f : (Fin m → K) →ₗ[K] (Fin n → K) =>
      (f : (Fin m → K) → (Fin n → K))) DFunLike.coe_injective
  letI : Fintype ((Fin m → K) →ₗ[K] (Fin n → K)) := Fintype.ofFinite _
  letI : Finite ((Fin n → K) →ₗ[K] (Fin m → K)) :=
    Finite.of_injective (fun f : (Fin n → K) →ₗ[K] (Fin m → K) =>
      (f : (Fin n → K) → (Fin m → K))) DFunLike.coe_injective
  letI : Fintype ((Fin n → K) →ₗ[K] (Fin m → K)) := Fintype.ofFinite _
  have hinv (Z : Bil K n m) :
      F Z = ∑ S : Bil K n m, fourierCoeff ψ F S * bilChar ψ S Z := by
    let G : ((Fin m → K) →ₗ[K] (Fin n → K)) → ℂ :=
      fun L => F (LinearMap.toMatrix' L)
    let b := traceCharBasis (K := K) (V := (Fin m → K)) (W := (Fin n → K)) ψ hψ
    have hrepr := congrFun (b.sum_repr G) Z.toLin'
    have hcoeff (S : Bil K n m) :
        b.repr G (matrix_frequency_equiv S) = fourierCoeff ψ F S := by
      exact matrix_semanticCoeff_eq_fourierCoeff ψ hψ F S
    rw [← Equiv.sum_comp matrix_frequency_equiv] at hrepr
    simp_rw [hcoeff] at hrepr
    simp only [G, b, traceCharBasis_apply] at hrepr
    rw [LinearMap.toMatrix'_toLin'] at hrepr
    have h2 (S : Bil K n m) : traceChar ψ (matrix_frequency_equiv S) (Matrix.mulVecLin Z) =
        bilChar ψ S Z := by
      rw [← Matrix.toLin'_apply']
      exact matrix_traceChar_eq_bilChar ψ S Z
    simpa [G, b, traceCharBasis_apply, h2] using hrepr.symm
  have hE (X : Bil K n m) :
      (∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
        F (X + Y₁ * Y₂)) / (Fintype.card K : ℂ) ^ (n+m) =
      ∑ S : Bil K n m,
        fourierCoeff ψ F S * (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) *
          bilChar ψ S X :=
    rankOnePerturb_fourier_expansion ψ hψ F X
  have hstarEig (S : Bil K n m) :
      star ((Fintype.card K : ℂ) ^ (-(S.rank : ℤ))) =
        (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) := by simp
  have horth (S T : Bil K n m) :
      cavg (fun X : Bil K n m => bilChar ψ S X * star (bilChar ψ T X)) =
        if S = T then 1 else 0 :=
    bilChar_orthogonality ψ hψ S T
  have hreplace :
      cavg (fun X => F X * star
        ((∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
          F (X + Y₁ * Y₂)) / (Fintype.card K : ℂ) ^ (n+m))) =
      cavg (fun X => (∑ S : Bil K n m, fourierCoeff ψ F S * bilChar ψ S X) *
        star (∑ S : Bil K n m,
          fourierCoeff ψ F S * (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) *
            bilChar ψ S X)) := by
    congr 1
    funext X
    rw [hinv, hE]
  rw [hreplace]
  unfold cavg
  simp only [star_sum, star_mul]
  have hdist (X : Bil K n m) :
      (∑ S : Bil K n m, fourierCoeff ψ F S * bilChar ψ S X) *
          (∑ T : Bil K n m,
            star (bilChar ψ T X) *
              star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
                star (fourierCoeff ψ F T)) =
        ∑ S : Bil K n m, ∑ T : Bil K n m,
          (fourierCoeff ψ F S * bilChar ψ S X) *
            (star (bilChar ψ T X) *
              star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
                star (fourierCoeff ψ F T)) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hdistSum :
      (∑ X : Bil K n m,
        (∑ S : Bil K n m, fourierCoeff ψ F S * bilChar ψ S X) *
          (∑ T : Bil K n m,
            star (bilChar ψ T X) *
              (star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
                star (fourierCoeff ψ F T)))) =
      ∑ X : Bil K n m, ∑ S : Bil K n m, ∑ T : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
          (star (bilChar ψ T X) *
            (star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
              star (fourierCoeff ψ F T))) := by
    apply Finset.sum_congr rfl
    intro X hX
    simpa [mul_assoc] using hdist X
  rw [hdistSum]
  have hswapX :
      (∑ X : Bil K n m, ∑ S : Bil K n m, ∑ T : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
          (star (bilChar ψ T X) *
            star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
              star (fourierCoeff ψ F T))) =
      ∑ S : Bil K n m, ∑ T : Bil K n m, ∑ X : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
          (star (bilChar ψ T X) *
            star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
              star (fourierCoeff ψ F T)) := by
    rw [Finset.sum_comm]
    have hswapXT (S : Bil K n m) :
        (∑ X : Bil K n m, ∑ T : Bil K n m,
          (fourierCoeff ψ F S * bilChar ψ S X) *
            (star (bilChar ψ T X) *
              star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
                star (fourierCoeff ψ F T))) =
        ∑ T : Bil K n m, ∑ X : Bil K n m,
          (fourierCoeff ψ F S * bilChar ψ S X) *
            (star (bilChar ψ T X) *
              star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
                star (fourierCoeff ψ F T)) := by
      rw [Finset.sum_comm]
    simp_rw [hswapXT]
  have hswapX' :
      (∑ X : Bil K n m, ∑ S : Bil K n m, ∑ T : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
          (star (bilChar ψ T X) *
            (star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
              star (fourierCoeff ψ F T)))) =
      ∑ S : Bil K n m, ∑ T : Bil K n m, ∑ X : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
          (star (bilChar ψ T X) *
            (star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
              star (fourierCoeff ψ F T))) := by
    simpa [mul_assoc] using hswapX
  rw [hswapX', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_div]
  have hfactor (T : Bil K n m) :
      (∑ X : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
          (star (bilChar ψ T X) *
            star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
              star (fourierCoeff ψ F T))) /
          (Fintype.card (Bil K n m) : ℂ) =
      fourierCoeff ψ F S * star (fourierCoeff ψ F T) *
        star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
          cavg (fun X : Bil K n m => bilChar ψ S X * star (bilChar ψ T X)) := by
    unfold cavg
    have h₁ :
        (∑ X : Bil K n m,
          (fourierCoeff ψ F S * bilChar ψ S X) *
            (star (bilChar ψ T X) *
              star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
                star (fourierCoeff ψ F T))) =
        fourierCoeff ψ F S * star (fourierCoeff ψ F T) *
          star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
            (∑ X : Bil K n m, bilChar ψ S X * star (bilChar ψ T X)) := by
      simp_rw [show ∀ X : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
            (star (bilChar ψ T X) *
              star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
                star (fourierCoeff ψ F T)) =
          (fourierCoeff ψ F S * star (fourierCoeff ψ F T) *
            star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ)))) *
              (bilChar ψ S X * star (bilChar ψ T X)) by intro X; ring]
      rw [Finset.mul_sum]
    rw [h₁]
    simp only [Finset.sum_apply]
    ring
  have hfactor' (T : Bil K n m) :
      (∑ X : Bil K n m,
        (fourierCoeff ψ F S * bilChar ψ S X) *
          (star (bilChar ψ T X) *
            (star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
              star (fourierCoeff ψ F T)))) /
          (Fintype.card (Bil K n m) : ℂ) =
      fourierCoeff ψ F S * star (fourierCoeff ψ F T) *
        star ((Fintype.card K : ℂ) ^ (-(T.rank : ℤ))) *
          cavg (fun X : Bil K n m => bilChar ψ S X * star (bilChar ψ T X)) := by
    simpa [mul_assoc] using hfactor T
  simp_rw [hfactor']
  rw [Finset.sum_eq_single S]
  · rw [horth, hstarEig]
    rw [if_pos rfl]
    ring
  · intro T hT hTS
    rw [horth]
    rw [if_neg hTS.symm]
    ring
  · intro hSnot
    exact (hSnot hS).elim

theorem innerAvg_rankOnePerturb_complex {n m : ℕ}
    (f : Bil K n m → ℝ) :
    (innerAvg f (rankOnePerturb f) : ℂ) =
      cavg (fun X : Bil K n m => (f X : ℂ) * star
        ((∑ Y₁ : Matrix (Fin n) (Fin 1) K, ∑ Y₂ : Matrix (Fin 1) (Fin m) K,
          (f (X + Y₁ * Y₂) : ℂ)) / (Fintype.card K : ℂ) ^ (n + m))) := by
  have hprod : (Fintype.card (Matrix (Fin n) (Fin 1) K) : ℂ) *
        Fintype.card (Matrix (Fin 1) (Fin m) K) =
        (Fintype.card K : ℂ) ^ (n + m) := by
    change (Fintype.card (Fin n → Fin 1 → K) : ℂ) *
      Fintype.card (Fin 1 → Fin m → K) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun]
    simp [Fintype.card_fin, pow_add]
  have hY2 : (Fintype.card (Matrix (Fin 1) (Fin m) K) : ℂ) ≠ 0 := by
    exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (Matrix (Fin 1) (Fin m) K) ≠ 0)
  unfold innerAvg rankOnePerturb avgOn cavg
  push_cast
  simp only [Finset.card_univ]
  apply congrArg (fun z : ℂ => z / Fintype.card (Bil K n m))
  apply Finset.sum_congr rfl
  intro X hX
  apply congrArg ((f X : ℂ) * ·)
  rw [← Finset.sum_div]
  rw [Finset.sum_div]
  simp only [star_div₀, star_sum]
  simp
  field_simp
  rw [← hprod]
  rw [← Finset.sum_div]
  field_simp [hY2]

/-- The real-valued form of `rankOnePerturb_fourier_quadratic`: `⟨f, Pf⟩` in terms of the Fourier
coefficients of `f` cast to `ℂ`, which are the same coefficients the linear-map formulation
uses. -/
theorem innerAvg_rankOnePerturb_fourier {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℝ) :
    ((innerAvg f (rankOnePerturb f) : ℂ)) =
      ∑ S : Bil K n m,
        (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) *
          (fourierCoeff ψ (fun X => (f X : ℂ)) S *
            star (fourierCoeff ψ (fun X => (f X : ℂ)) S)) := by
  rw [innerAvg_rankOnePerturb_complex]
  exact rankOnePerturb_fourier_quadratic ψ hψ (fun X => (f X : ℂ))

/-- `innerAvg_rankOnePerturb_fourier` grouped by the rank `d` of the frequency: the level-`d`
mass is weighted by `q^{-d}`. -/
theorem innerAvg_rankOnePerturb_fourier_by_rank {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℝ) :
    ((innerAvg f (rankOnePerturb f) : ℂ)) =
      ∑ d ∈ Finset.range (min n m + 1),
        (Fintype.card K : ℂ) ^ (-(d : ℤ)) *
          ∑ S ∈ Finset.univ.filter (fun S : Bil K n m => S.rank = d),
            fourierCoeff ψ (fun X => (f X : ℂ)) S *
              star (fourierCoeff ψ (fun X => (f X : ℂ)) S) := by
  rw [innerAvg_rankOnePerturb_fourier ψ hψ f]
  let s : Finset (Bil K n m) := Finset.univ
  let t : Finset ℕ := Finset.range (min n m + 1)
  let g : Bil K n m → ℕ := fun S => S.rank
  let hcoef : Bil K n m → ℂ := fun S =>
    (Fintype.card K : ℂ) ^ (-(S.rank : ℤ)) *
      (fourierCoeff ψ (fun X => (f X : ℂ)) S *
        star (fourierCoeff ψ (fun X => (f X : ℂ)) S))
  have hmap : ∀ S ∈ s, g S ∈ t := by
    intro S hS
    dsimp [g, t]
    have hn : S.rank ≤ n := by
      simpa [Fintype.card_fin] using S.rank_le_card_height
    have hm : S.rank ≤ m := by
      simpa [Fintype.card_fin] using S.rank_le_card_width
    exact Finset.mem_range.mpr (by omega)
  have hgroup := Finset.sum_fiberwise_of_maps_to (s := s) (t := t) (g := g) hmap hcoef
  rw [← hgroup]
  dsimp [s, t, g, hcoef]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mem_filter] at hS
  rw [hS.2]

/-- `𝔼[g ḡ]` is the cast of the second moment `mom 2 g`. -/
theorem cavg_self_eq_mom2 {n m : ℕ} (g : Bil K n m → ℂ) :
    ((mom 2 g : ℝ) : ℂ) = cavg (fun X => g X * star (g X)) := by
  unfold mom cavg avgOn
  simp only [Finset.card_univ]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro X hX
  change (↑‖g X‖ ^ 2 : ℂ) = g X * (starRingEnd ℂ) (g X)
  rw [Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq]
  norm_cast

/-- Parseval for the matrix Fourier coefficients, deduced from the Parseval theorem for linear
maps through the matrix-frequency equivalence. -/
theorem fourierCoeff_parseval_mom2 {n m : ℕ} (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : Bil K n m → ℂ) :
    mom 2 f = ∑ S : Bil K n m, ‖fourierCoeff ψ f S‖ ^ 2 := by
  classical
  letI : Finite ((Fin m → K) →ₗ[K] (Fin n → K)) :=
    Finite.of_injective (fun L : (Fin m → K) →ₗ[K] (Fin n → K) =>
      (L : (Fin m → K) → (Fin n → K))) DFunLike.coe_injective
  letI : Fintype ((Fin m → K) →ₗ[K] (Fin n → K)) := Fintype.ofFinite _
  letI : Finite ((Fin n → K) →ₗ[K] (Fin m → K)) :=
    Finite.of_injective (fun L : (Fin n → K) →ₗ[K] (Fin m → K) =>
      (L : (Fin n → K) → (Fin m → K))) DFunLike.coe_injective
  letI : Fintype ((Fin n → K) →ₗ[K] (Fin m → K)) := Fintype.ofFinite _
  let G : ((Fin m → K) →ₗ[K] (Fin n → K)) → ℂ :=
    fun L => f (LinearMap.toMatrix' L)
  have hp := semantic_parseval (ψ := ψ) (hψ := hψ) G
  rw [matrix_l2NormSq_eq_mom2 f] at hp
  have hcoeff (S : Bil K n m) :
      semanticCoeff ψ hψ G (matrix_frequency_equiv S) = fourierCoeff ψ f S := by
    exact matrix_semanticCoeff_eq_fourierCoeff ψ hψ f S
  rw [← Equiv.sum_comp matrix_frequency_equiv] at hp
  simp_rw [hcoeff] at hp
  exact hp

/-- `⟨f, Pf⟩ = ∑_d q^{-d} ‖f^{=d}‖₂²`: the rank-grouped form in terms of the second moments of the
level parts. -/
theorem innerAvg_rankOnePerturb_fourier_by_rank_moment {n m : ℕ}
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : Bil K n m → ℝ) :
    ((innerAvg f (rankOnePerturb f) : ℂ)) =
      ∑ d ∈ Finset.range (min n m + 1),
        (Fintype.card K : ℂ) ^ (-(d : ℤ)) *
          (mom 2 (levelPart ψ d (fun X => (f X : ℂ))) : ℂ) := by
  rw [innerAvg_rankOnePerturb_fourier_by_rank ψ hψ f]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← levelPart_pairing_self ψ hψ d (fun X => (f X : ℂ))]
  rw [← cavg_self_eq_mom2 (levelPart ψ d (fun X => (f X : ℂ)))]

/-- **EKL Theorem 69**: small-set expansion in the shortcode graph.  TR26-179 Appendix D cites
this as **Lemma D.5**.  (The number 69 is the position of the theorem among the numbered
environments of the arXiv version.)  If `S` is nonempty and its indicator is
`(r + 1, q^{-C₀ r²})`-restriction global, then a uniformly random rank-one step from a uniform
point of `S` stays in `S` with probability `escapeProb S < q^{-r}`.

Beware the notation clash: the `r` here is the index that TR26-179 calls `q`, while `q` here is
the field size (which is `2` in TR26-179).

The hypothesis `0 < r` is **not** cosmetic and is not written in the source (EKL say only
"let `r ∈ ℕ`").  At `r = 0` the globalness hypothesis degenerates to `𝔼[1_S] ≤ 1`, which
`S = univ` satisfies, while the conclusion asserts `escapeProb S < 1`, which `S = univ`
violates. -/
theorem theorem69 :
    ∃ C₀ : ℕ, 0 < C₀ ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n m r : ℕ), 0 < r →
        ∀ S : Finset (Bil K n m), S.Nonempty →
        IsRestrictionGlobal (r + 1) ((Fintype.card K : ℝ) ^ (-(C₀ * r ^ 2 : ℤ))) (ind S) →
        escapeProb S < (Fintype.card K : ℝ) ^ (-(r : ℤ)) := by
  refine ⟨512, by norm_num, ?_⟩
  intro K _ _ _ n m r hr S hS hglobal
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (1 : K))).2 one_ne_zero
  have hψne : ψ ≠ 1 := by
    intro he
    apply hψ
    simp [he]
  have hspec := innerAvg_rankOnePerturb_fourier_by_rank_moment
    (K := K) ψ hψne (ind S)
  have hreal : innerAvg (ind S) (rankOnePerturb (ind S)) =
      ∑ d ∈ Finset.range (min n m + 1),
        (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
          mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ))) := by
    apply Complex.ofReal_injective
    calc
      (innerAvg (ind S) (rankOnePerturb (ind S)) : ℂ) =
          ∑ d ∈ Finset.range (min n m + 1),
            (Fintype.card K : ℂ) ^ (-(d : ℤ)) *
              (mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ))) : ℂ) := hspec
      _ = ((∑ d ∈ Finset.range (min n m + 1),
          (Fintype.card K : ℝ) ^ (-(d : ℤ)) *
            mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ))) : ℝ) : ℂ) := by
        push_cast
        apply Finset.sum_congr rfl
        intro d hd
        norm_cast
  let μ : ℝ := avgOn (Finset.univ : Finset (Bil K n m)) (ind S)
  have hμpos : 0 < μ := by
    dsimp [μ, avgOn, ind]
    have hsum : (∑ x : Bil K n m, if x ∈ S then (1 : ℝ) else 0) = S.card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      norm_num
    rw [hsum]
    have hScard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hcard : (0 : ℝ) < Fintype.card (Bil K n m) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Bil K n m))
    exact div_pos (by simpa using hScard) hcard
  have htotalc :
      (∑ d ∈ Finset.range (min n m + 1),
        (mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ))) : ℂ)) =
        (mom 2 (fun X : Bil K n m => ((ind S) X : ℂ)) : ℂ) := by
    rw [fourierCoeff_parseval_mom2 ψ hψne]
    have hlev (d : ℕ) :
        (mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ))) : ℂ) =
          ∑ T ∈ Finset.univ.filter (fun T : Bil K n m => T.rank = d),
            fourierCoeff ψ (fun X => ((ind S) X : ℂ)) T *
              star (fourierCoeff ψ (fun X => ((ind S) X : ℂ)) T) := by
      rw [cavg_self_eq_mom2 (levelPart ψ d (fun X => ((ind S) X : ℂ)))]
      exact levelPart_pairing_self ψ hψne d (fun X => ((ind S) X : ℂ))
    simp_rw [hlev]
    let s : Finset (Bil K n m) := Finset.univ
    let t : Finset ℕ := Finset.range (min n m + 1)
    let g : Bil K n m → ℕ := fun T => T.rank
    let u : Bil K n m → ℂ := fun T =>
      fourierCoeff ψ (fun X => ((ind S) X : ℂ)) T *
        star (fourierCoeff ψ (fun X => ((ind S) X : ℂ)) T)
    have hmap : ∀ T ∈ s, g T ∈ t := by
      intro T hT
      dsimp [s, g, t]
      have hn : T.rank ≤ n := by
        simpa [Fintype.card_fin] using T.rank_le_card_height
      have hm : T.rank ≤ m := by
        simpa [Fintype.card_fin] using T.rank_le_card_width
      exact Finset.mem_range.mpr (by omega)
    have hgroup := Finset.sum_fiberwise_of_maps_to
      (s := s) (t := t) (g := g) hmap u
    rw [hgroup]
    have hprod (T : Bil K n m) :
        u T = (‖fourierCoeff ψ (fun X => ((ind S) X : ℂ)) T‖ ^ 2 : ℂ) := by
      dsimp [u]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    simp_rw [hprod]
    push_cast
    simp [s]
  have htotal :
      (∑ d ∈ Finset.range (min n m + 1),
        mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ)))) =
        mom 2 (fun X : Bil K n m => ((ind S) X : ℂ)) := by
    apply Complex.ofReal_injective
    push_cast
    exact htotalc
  have hmom : mom 2 (fun X : Bil K n m => ((ind S) X : ℂ)) = μ := by
    simp [mom, μ, avgOn, ind]
  have h01 : ∀ X : Bil K n m, ind S X = 0 ∨ ind S X = 1 := by
    intro X
    by_cases hX : X ∈ S <;> simp [ind, hX]
  have hlow (d : ℕ) (hd : d ≤ r + 1) :
      mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ))) ≤
        (Fintype.card K : ℝ) ^ (-(8 * r ^ 2 : ℤ)) * μ := by
    have hg : IsRestrictionGlobal d
        ((Fintype.card K : ℝ) ^ (-(512 * r ^ 2 : ℤ))) (ind S) := by
      intro i j hij U V X Y hn
      exact hglobal i j (by omega) U V X Y hn
    have hh := levelD_inequality K ψ hψne n m d
      ((Fintype.card K : ℝ) ^ (-(512 * r ^ 2 : ℤ))) (ind S) h01 hg
    have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
      have hc : 1 < Nat.card K := Finite.one_lt_card
      rw [Nat.card_eq_fintype_card] at hc
      exact_mod_cast (show 2 ≤ Fintype.card K by omega)
    have hq0 : 0 ≤ (Fintype.card K : ℝ) := by positivity
    have hq1 : 1 ≤ (Fintype.card K : ℝ) := by linarith
    have hqne : (Fintype.card K : ℝ) ≠ 0 := by linarith
    have hroot :
        (Fintype.card K : ℝ) ^ (30 * d ^ 2) *
            ((Fintype.card K : ℝ) ^ (-(512 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) ≤
          (Fintype.card K : ℝ) ^ (-(8 * r ^ 2 : ℤ)) := by
      have he : ((Fintype.card K : ℝ) ^ (-(512 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) =
          (Fintype.card K : ℝ) ^ (-(128 * r ^ 2 : ℤ)) := by
        rw [← Real.rpow_intCast_mul hq0, ← Real.rpow_intCast]
        congr 1
        push_cast
        ring
      rw [he, ← zpow_natCast, ← zpow_add₀ hqne]
      apply zpow_le_zpow_right₀ hq1
      have hdn : d ≤ 2 * r := by omega
      have hs := Nat.pow_le_pow_left hdn 2
      push_cast
      nlinarith
    calc
      _ ≤ (Fintype.card K : ℝ) ^ (30 * d ^ 2) *
          ((Fintype.card K : ℝ) ^ (-(512 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) *
            mom 2 (fun X : Bil K n m => ((ind S) X : ℂ)) := hh
      _ = (Fintype.card K : ℝ) ^ (30 * d ^ 2) *
          ((Fintype.card K : ℝ) ^ (-(512 * r ^ 2 : ℤ))) ^ ((1 : ℝ) / 4) * μ := by
            rw [hmom]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right hroot (le_of_lt hμpos)
  let q : ℝ := Fintype.card K
  let M : ℕ → ℝ := fun d =>
    mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ)))
  let a : ℝ := q ^ (-(8 * r ^ 2 : ℤ)) * μ
  have hMnonneg : ∀ d, 0 ≤ M d := by
    intro d
    dsimp [M, mom, avgOn]
    positivity
  have hMlow : ∀ d, d ≤ r + 1 → M d ≤ a := by
    intro d hd
    dsimp [M, a, q]
    exact hlow d hd
  have hmass : (∑ d ∈ Finset.range (min n m + 1), M d) ≤ μ := by
    calc
      _ = ∑ d ∈ Finset.range (min n m + 1),
          mom 2 (levelPart ψ d (fun X => ((ind S) X : ℂ))) := by rfl
      _ = μ := by rw [htotal, hmom]
      _ ≤ μ := le_rfl
  have hq : (1 : ℝ) ≤ q := by
    dsimp [q]
    have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
      have hc : 1 < Nat.card K := Finite.one_lt_card
      rw [Nat.card_eq_fintype_card] at hc
      exact_mod_cast (show 2 ≤ Fintype.card K by omega)
    linarith
  have hq2 : (2 : ℝ) ≤ q := by
    dsimp [q]
    have hc : 1 < Nat.card K := Finite.one_lt_card
    rw [Nat.card_eq_fintype_card] at hc
    exact_mod_cast (show 2 ≤ Fintype.card K by omega)
  have hsplit :
      (∑ d ∈ Finset.range (min n m + 1),
        q ^ (-(d : ℤ)) * M d) ≤
        (r + 2 : ℕ) * a + q ^ (-((r + 2 : ℕ) : ℤ)) * μ := by
    classical
    have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    let lo := (Finset.range (min n m + 1)).filter (fun d => d ≤ r + 1)
    let hi := (Finset.range (min n m + 1)).filter (fun d => ¬d ≤ r + 1)
    have hloCard : lo.card ≤ r + 2 := by
      calc
        lo.card ≤ (Finset.range (r + 2)).card := Finset.card_le_card (by
          intro d hd
          have hh := (Finset.mem_filter.mp hd).2
          exact Finset.mem_range.mpr (by omega))
        _ = r + 2 := Finset.card_range _
    have hlo : (∑ d ∈ lo, q ^ (-(d : ℤ)) * M d) ≤ (r + 2 : ℕ) * a := by
      calc
        _ ≤ ∑ d ∈ lo, a := by
          apply Finset.sum_le_sum
          intro d hd
          have hw : q ^ (-(d : ℤ)) ≤ 1 := by
            calc
              _ ≤ q ^ (0 : ℤ) := zpow_le_zpow_right₀ hq (by omega)
              _ = 1 := zpow_zero q
          exact (mul_le_mul_of_nonneg_right hw (hMnonneg d)).trans (by
            rw [one_mul]
            exact hMlow d (Finset.mem_filter.mp hd).2)
        _ = (lo.card : ℝ) * a := by simp
        _ ≤ (r + 2 : ℕ) * a :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hloCard) (by
            dsimp [a]
            positivity)
    have hhi :
        (∑ d ∈ hi, q ^ (-(d : ℤ)) * M d) ≤
          q ^ (-((r + 2 : ℕ) : ℤ)) * μ := by
      calc
        _ ≤ ∑ d ∈ hi, q ^ (-((r + 2 : ℕ) : ℤ)) * M d := by
          apply Finset.sum_le_sum
          intro d hd
          have hh := (Finset.mem_filter.mp hd).2
          exact mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ hq (by omega)) (hMnonneg d)
        _ = q ^ (-((r + 2 : ℕ) : ℤ)) * (∑ d ∈ hi, M d) :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ q ^ (-((r + 2 : ℕ) : ℤ)) * μ := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (zpow_pos hqpos _))
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (by intro d hd hn; exact hMnonneg d)).trans hmass
    have hsplit' := Finset.sum_filter_add_sum_filter_not
      (Finset.range (min n m + 1)) (fun d => d ≤ r + 1)
      (fun d => q ^ (-(d : ℤ)) * M d)
    exact hsplit'.symm.le.trans (add_le_add hlo hhi)
  have hbound : innerAvg (ind S) (rankOnePerturb (ind S)) ≤
      (r + 2 : ℕ) * a + q ^ (-((r + 2 : ℕ) : ℤ)) * μ := by
    rw [hreal]
    simpa [M, q, a] using hsplit
  have hscalar1 : (r + 2 : ℝ) * q ^ (-(8 * r ^ 2 : ℤ)) ≤
      q ^ (-((r + 2 : ℕ) : ℤ)) := by
    have hq0 : 0 ≤ q := le_of_lt (lt_of_lt_of_le zero_lt_one hq)
    have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hqne : q ≠ 0 := ne_of_gt hqpos
    have hcount : (r + 2 : ℝ) ≤ q ^ (r + 1) := by
      have hn : r + 2 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self
      have hn' : (r + 2 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by exact_mod_cast hn
      exact hn'.trans (pow_le_pow_left₀ (by norm_num) hq2 _)
    calc
      _ ≤ q ^ (r + 1) * q ^ (-(8 * r ^ 2 : ℤ)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = q ^ ((r + 1 : ℕ) + -(8 * r ^ 2 : ℤ)) := by
        rw [zpow_add₀ hqne, zpow_natCast]
      _ ≤ _ := by
        apply zpow_le_zpow_right₀ hq
        push_cast
        have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
        nlinarith [sq_nonneg (r - 1 : ℤ)]
  have hscalar2 : 2 * q ^ (-((r + 2 : ℕ) : ℤ)) < q ^ (-(r : ℤ)) := by
    have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hs : (2 : ℝ) < q ^ (2 : ℕ) := by
      have hq2 : (2 : ℝ) ≤ q := by
        dsimp [q]
        have hc : 1 < Nat.card K := Finite.one_lt_card
        rw [Nat.card_eq_fintype_card] at hc
        exact_mod_cast (show 2 ≤ Fintype.card K by omega)
      nlinarith [sq_nonneg (q - 2)]
    calc
      _ < q ^ (2 : ℕ) * q ^ (-((r + 2 : ℕ) : ℤ)) :=
        mul_lt_mul_of_pos_right hs (zpow_pos hqpos _)
      _ = _ := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hqpos)]
        congr 1
        omega
  have hinner : innerAvg (ind S) (rankOnePerturb (ind S)) < q ^ (-(r : ℤ)) * μ := by
    calc
      _ ≤ (r + 2 : ℕ) * a + q ^ (-((r + 2 : ℕ) : ℤ)) * μ := hbound
      _ = ((r + 2 : ℝ) * q ^ (-(8 * r ^ 2 : ℤ)) +
          q ^ (-((r + 2 : ℕ) : ℤ))) * μ := by
        dsimp [a]
        push_cast
        ring
      _ ≤ (q ^ (-((r + 2 : ℕ) : ℤ)) +
          q ^ (-((r + 2 : ℕ) : ℤ))) * μ := by
        gcongr
      _ < q ^ (-(r : ℤ)) * μ := by
        have hh := mul_lt_mul_of_pos_right hscalar2 hμpos
        simpa [two_mul] using hh
  have hquad : innerAvg (ind S) (rankOnePerturb (ind S)) =
      μ * avgOn S (fun A => rankOnePerturb (ind S) A) := by
    dsimp [innerAvg, μ, avgOn]
    simp only [ind, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hsum : (∑ x : Bil K n m, if x ∈ S then (1 : ℝ) else 0) = S.card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      norm_num
    rw [hsum]
    have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hNpos : (0 : ℝ) < Fintype.card (Bil K n m) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Bil K n m))
    field_simp [ne_of_gt hSpos, ne_of_gt hNpos]
    simp
  have havg : avgOn S (fun A => rankOnePerturb (ind S) A) <
      q ^ (-(r : ℤ)) := by
    have hmul : μ * avgOn S (fun A => rankOnePerturb (ind S) A) <
        q ^ (-(r : ℤ)) * μ := by
      rw [← hquad]
      exact hinner
    exact lt_of_mul_lt_mul_right
      (by simpa only [mul_comm μ (avgOn S (fun A => rankOnePerturb (ind S) A))] using hmul)
      hμpos.le
  exact (escapeProb_le_rankOnePerturb_indicator S hS).trans_lt havg

/-- **EKL Theorem 5**, the corollary form quoted in the introduction: globalness is only needed
at index `C₁ r` rather than `r + 1`.

As for `theorem69`, `0 < r` is required: at `r = 0` both the index and the exponent collapse and
`S = univ` is a counterexample. -/
theorem theorem_ssesc :
    ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n m r : ℕ), 0 < r →
        ∀ S : Finset (Bil K n m), S.Nonempty →
        IsRestrictionGlobal (C₁ * r) ((Fintype.card K : ℝ) ^ (-(C₂ * r ^ 2 : ℤ))) (ind S) →
        escapeProb S < (Fintype.card K : ℝ) ^ (-(r : ℤ)) := by
  obtain ⟨C₀, hC₀, h69⟩ := theorem69
  refine ⟨2, C₀, by norm_num, hC₀, ?_⟩
  intro K _ _ _ n m r hr S hS hglobal
  apply h69 K n m r hr S hS
  intro i j hij U V X Y hnon
  apply hglobal i j (by omega) U V X Y hnon


-- TR26-179 Lemma D.5 is proved in Grassmann.EKL.RankLeOneOperator, after its spectral bound.

end TR26179

end Grassmann.EKL

end
