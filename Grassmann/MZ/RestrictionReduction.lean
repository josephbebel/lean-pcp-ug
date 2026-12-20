import ForMathlib.LinearAlgebra.IndependentRows
import Grassmann.MZ.Definitions

/-!
# Algebraic reductions of a zoom restriction (Minzer–Zheng, Lemma A.17)

The linear-algebra facts behind Lemma A.17 of Minzer–Zheng, *Near optimal alphabet-soundness
tradeoff PCPs*: `colIndicator` is invariant under changes of coordinates on the columns, a zoom
restriction can be replaced by one whose source columns are linearly independent
(`exists_independent_source_replacement`), the fixed-prefix fiber average depends only on the
range of the target matrix (`avgOn_fixedPrefixConcat_eq_of_range_eq`), and a uniformly random
`a × b` matrix with `a < b` has independent rows with probability at least `1/2`
(`independent_row_probability_half`).
-/

noncomputable section

namespace Grassmann.MZ

export ForMathlib (card_rowIndependent_matrices one_sub_sum_le_prod sum_range_powers_lt
  geometric_product_half independent_row_probability_half)

open EKL

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-! ## Source-basis invariance of `colIndicator` -/

theorem colIndicator_eq_zero_of_rank_lt {n l : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K))) (X : Bil K n l)
    (hX : Matrix.rank X < l) : colIndicator l 𝓛 X = 0 := by
  classical
  unfold colIndicator
  simp [Nat.ne_of_lt hX]

theorem colIndicator_eq_zero_of_rank_ne {n l : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K))) (X : Bil K n l)
    (hX : Matrix.rank X ≠ l) : colIndicator l 𝓛 X = 0 := by
  classical
  unfold colIndicator
  simp [hX]

/-- A.17's source-basis invariance: changing coordinates on the columns preserves the
column span and hence the indicator. -/
theorem colIndicator_mul_of_isUnit_det {n l : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K))) (X : Bil K n l)
    (A : Matrix (Fin l) (Fin l) K) (hA : IsUnit A.det) :
    colIndicator l 𝓛 (X * A) = colIndicator l 𝓛 X := by
  classical
  have hsurj : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨Matrix.mulVec A⁻¹ y, ?_⟩
    change Matrix.mulVec A (Matrix.mulVec A⁻¹ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA]
    simp
  have htop : LinearMap.range A.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 hsurj
  have hrange : LinearMap.range (X * A).mulVecLin = LinearMap.range X.mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ htop]
  have hrank : (X * A).rank = X.rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det A X hA
  unfold colIndicator
  rw [hrank, hrange]

/-! ## Fixed-prefix concatenation -/

/-- The matrix `[v | N]` used in the normal-form fiber of Lemmas A.17 and A.18. Its columns are
indexed by `Fin (a + b)` through the canonical sum equivalence, so that it is a `Bil` rather than
a pair of matrices. -/
def fixedPrefixConcat {n a b : ℕ} (v : Matrix (Fin n) (Fin a) K)
    (N : Matrix (Fin n) (Fin b) K) : Matrix (Fin n) (Fin (a + b)) K :=
  Matrix.reindex (Equiv.refl _) (finSumFinEquiv (m := a) (n := b))
    (Matrix.fromCols v N)

theorem fixedPrefixConcat_left {n a b : ℕ} (v : Matrix (Fin n) (Fin a) K)
    (N : Matrix (Fin n) (Fin b) K) (x : Fin n) (i : Fin a) :
    fixedPrefixConcat v N x (Fin.castAdd b i) = v x i := by
  simp [fixedPrefixConcat, Matrix.reindex, Matrix.fromCols]

theorem fixedPrefixConcat_right {n a b : ℕ} (v : Matrix (Fin n) (Fin a) K)
    (N : Matrix (Fin n) (Fin b) K) (x : Fin n) (i : Fin b) :
    fixedPrefixConcat v N x (Fin.natAdd a i) = N x i := by
  simp [fixedPrefixConcat, Matrix.reindex, Matrix.fromCols]

/-- The block-diagonal change of coordinates `diag(1, A)` on the full source `Fin (a + b)`.
By `fixedPrefixConcat_mul_block`, right multiplication by it changes only the tail of a
fixed-prefix concatenation. -/
def fixedPrefixBlock {a b : ℕ} (A : Matrix (Fin b) (Fin b) K) :
    Matrix (Fin (a + b)) (Fin (a + b)) K :=
  Matrix.reindex (finSumFinEquiv (m := a) (n := b))
    (finSumFinEquiv (m := a) (n := b)) (Matrix.fromBlocks 1 0 0 A)

theorem fixedPrefixConcat_mul_block {n a b : ℕ}
    (v : Matrix (Fin n) (Fin a) K) (N : Matrix (Fin n) (Fin b) K)
    (A : Matrix (Fin b) (Fin b) K) :
    fixedPrefixConcat v (N * A) = fixedPrefixConcat v N * fixedPrefixBlock A := by
  let e : Fin (a + b) ≃ Fin a ⊕ Fin b :=
    (finSumFinEquiv (m := a) (n := b)).symm
  change (Matrix.fromCols v (N * A)).submatrix (Equiv.refl _) e =
    (Matrix.fromCols v N).submatrix (Equiv.refl _) e *
      (Matrix.fromBlocks 1 0 0 A).submatrix e e
  rw [Matrix.submatrix_mul_equiv]
  rw [Matrix.fromCols_mul_fromBlocks]
  simp

theorem fixedPrefixBlock_isUnit_det {a b : ℕ} (A : Matrix (Fin b) (Fin b) K)
    (hA : IsUnit A.det) : IsUnit (fixedPrefixBlock (a := a) A).det := by
  unfold fixedPrefixBlock
  rw [Matrix.det_reindex, Matrix.det_fromBlocks_zero₂₁]
  simpa using hA

theorem colIndicator_fixedPrefixConcat_rightChange {n a b : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (v : Matrix (Fin n) (Fin a) K) (N : Matrix (Fin n) (Fin b) K)
    (A : Matrix (Fin b) (Fin b) K) (hA : IsUnit A.det) :
    colIndicator (a + b) 𝓛 (fixedPrefixConcat v (N * A)) =
      colIndicator (a + b) 𝓛 (fixedPrefixConcat v N) := by
  rw [fixedPrefixConcat_mul_block]
  exact colIndicator_mul_of_isUnit_det 𝓛 _ _ (fixedPrefixBlock_isUnit_det (a := a) A hA)

theorem mem_zoomSet_source_basisChange_iff {n l i j : ℕ}
    (U : Matrix (Fin l) (Fin i) K) (V : Matrix (Fin n) (Fin i) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin l) K)
    (A : Matrix (Fin l) (Fin l) K) (hA : IsUnit A.det)
    (M : Bil K n l) :
    M * A⁻¹ ∈ EKL.zoomSet (A * U) V X (Y * A⁻¹) ↔
      M ∈ EKL.zoomSet U V X Y := by
  unfold EKL.zoomSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hU, hX⟩
    constructor
    · have hcancel : A⁻¹ * (A * U) = U := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
      rw [Matrix.mul_assoc, hcancel] at hU
      exact hU
    · have hh := congrArg (fun B => B * A) hX
      simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.mul_one] at hh
      exact hh
  · rintro ⟨hU, hX⟩
    constructor
    · rw [Matrix.mul_assoc]
      have hcancel : A⁻¹ * (A * U) = U := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
      rw [hcancel]
      exact hU
    · rw [← Matrix.mul_assoc, hX]

theorem avgOn_colIndicator_source_basisChange {n l i j : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (U : Matrix (Fin l) (Fin i) K) (V : Matrix (Fin n) (Fin i) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin l) K)
    (A : Matrix (Fin l) (Fin l) K) (hA : IsUnit A.det) :
    EKL.avgOn (EKL.zoomSet (A * U) V X (Y * A⁻¹))
        (fun M => colIndicator l 𝓛 M ^ 2) =
      EKL.avgOn (EKL.zoomSet U V X Y) (fun M => colIndicator l 𝓛 M ^ 2) := by
  let e : Bil K n l ≃ Bil K n l :=
    { toFun := fun M => M * A⁻¹
      invFun := fun M => M * A
      left_inv := by
        intro M
        dsimp
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
      right_inv := by
        intro M
        dsimp
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one] }
  have hst : ∀ M, M ∈ EKL.zoomSet U V X Y ↔ e M ∈
      EKL.zoomSet (A * U) V X (Y * A⁻¹) := by
    intro M
    exact (mem_zoomSet_source_basisChange_iff U V X Y A hA M).symm
  have hfg : ∀ M,
      colIndicator l 𝓛 (e M) ^ 2 = colIndicator l 𝓛 M ^ 2 := by
    intro M
    dsimp [e]
    have hcov := colIndicator_mul_of_isUnit_det 𝓛 (M * A⁻¹) A hA
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.mul_one] at hcov
    rw [← hcov]
  unfold EKL.avgOn
  have hsum :
      (∑ M ∈ EKL.zoomSet U V X Y, colIndicator l 𝓛 M ^ 2) =
        ∑ M ∈ EKL.zoomSet (A * U) V X (Y * A⁻¹), colIndicator l 𝓛 M ^ 2 := by
    exact Finset.sum_equiv e hst (fun M _ => (hfg M).symm)
  rw [hsum, Finset.card_equiv e hst]

theorem exists_linearEquiv_map_of_independent {i l : ℕ}
    (u v : Fin i → (Fin l → K)) (hu : LinearIndependent K u) (hv : LinearIndependent K v) :
    ∃ e : (Fin l → K) ≃ₗ[K] (Fin l → K), ∀ j, e (u j) = v j := by
  let f : Submodule.span K (Set.range u) ≃ₗ[K] Submodule.span K (Set.range v) :=
    (Module.Basis.span hu).equiv (Module.Basis.span hv) (Equiv.refl _)
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨e, ?_⟩
  intro j
  have hh := he (Module.Basis.span hu j)
  change _ = _ at hh
  simp only [f, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.coe_span_apply] at hh
  exact hh.symm

theorem standardize_independent_columns {i l : ℕ} (hi : i ≤ l)
    (u : Fin i → (Fin l → K)) (hu : LinearIndependent K u) :
    ∃ e : (Fin l → K) ≃ₗ[K] (Fin l → K),
      ∀ j, e (u j) = Pi.single (Fin.castLE hi j) 1 := by
  let v : Fin i → (Fin l → K) := fun j => Pi.single (Fin.castLE hi j) 1
  have hv : LinearIndependent K v := by
    dsimp [v]
    convert (Pi.basisFun K (Fin l)).linearIndependent.comp (Fin.castLE hi)
        (Fin.castLE_injective hi) using 1
    simp [Function.comp_def, Pi.basisFun_apply]
  exact exists_linearEquiv_map_of_independent u v hu hv

theorem source_matrix_normalizer {i l : ℕ} (U : Matrix (Fin l) (Fin i) K)
    (hi : i ≤ l) (hU : LinearIndependent K U.col) :
    ∃ A : Matrix (Fin l) (Fin l) K, IsUnit A.det ∧
      ∀ j, (A * U).col j = Pi.single (Fin.castLE hi j) 1 := by
  obtain ⟨e, he⟩ := standardize_independent_columns hi U.col hU
  let A : Matrix (Fin l) (Fin l) K := LinearMap.toMatrix' e.toLinearMap
  have hdet : IsUnit A.det := by
    unfold A
    rw [LinearMap.det_toMatrix']
    exact e.isUnit_det'
  refine ⟨A, hdet, ?_⟩
  intro j
  have hact : A.mulVec (U.col j) = Pi.single (Fin.castLE hi j) 1 := by
    change (LinearMap.toMatrix' e.toLinearMap).mulVec (U.col j) = _
    rw [LinearMap.toMatrix'_mulVec]
    exact he j
  ext k
  change (A.mulVec (U.col j)) k = _
  rw [hact]

theorem zoomSet_eq_of_source_span_eq {n l i j r : ℕ}
    (U : Matrix (Fin l) (Fin i) K) (B : Matrix (Fin l) (Fin r) K)
    (V : Matrix (Fin n) (Fin i) K) (V' : Matrix (Fin n) (Fin r) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin l) K)
    (M₀ : Matrix (Fin n) (Fin l) K)
    (hV : M₀ * U = V) (hV' : M₀ * B = V')
    (hspan : Submodule.span K (Set.range U.col) =
      Submodule.span K (Set.range B.col)) :
    EKL.zoomSet U V X Y = EKL.zoomSet B V' X Y := by
  classical
  have hiff : ∀ M : Matrix (Fin n) (Fin l) K,
      M * U = M₀ * U ↔ M * B = M₀ * B := by
    intro M
    let D : (Fin l → K) →ₗ[K] (Fin n → K) :=
      (M - M₀).mulVecLin
    have hgen : ∀ {a : ℕ} (C : Matrix (Fin l) (Fin a) K),
        Submodule.span K (Set.range C.col) ≤ D.ker ↔
          M * C = M₀ * C := by
      intro a C
      rw [Submodule.span_le]
      constructor
      · intro hC
        ext x k
        have hk := hC ⟨k, rfl⟩
        change D (C.col k) = 0 at hk
        have hz := congrFun hk x
        change ((M - M₀) * C) x k = 0 at hz
        rw [Matrix.sub_mul] at hz
        exact sub_eq_zero.mp hz
      · intro hC x hx
        rcases hx with ⟨k, rfl⟩
        change D (C.col k) = 0
        change ((M - M₀) * C).col k = 0
        have hc := congrArg (fun Z => Z.col k) hC
        ext x
        rw [Matrix.sub_mul]
        exact sub_eq_zero.mpr (congrFun hc x)
    rw [← hgen U, ← hgen B, hspan]
  ext M
  simp only [EKL.zoomSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hV, ← hV', hiff M]

/-- If `M₀ * U = V`, the zoom set `zoomSet U V X Y` equals one whose source matrix `B` has
linearly independent columns spanning the same space as the columns of `U`. -/
theorem exists_independent_source_replacement {n l i j : ℕ}
    (U : Matrix (Fin l) (Fin i) K) (V : Matrix (Fin n) (Fin i) K)
    (X : Matrix (Fin j) (Fin n) K) (Y : Matrix (Fin j) (Fin l) K)
    (M₀ : Matrix (Fin n) (Fin l) K) (hV : M₀ * U = V) :
    ∃ (r : ℕ) (B : Matrix (Fin l) (Fin r) K), r ≤ i ∧
      LinearIndependent K B.col ∧
      Submodule.span K (Set.range U.col) = Submodule.span K (Set.range B.col) ∧
      EKL.zoomSet U V X Y = EKL.zoomSet B (M₀ * B) X Y := by
  let R := LinearMap.range U.mulVecLin
  let b := Module.finBasis K R
  let B : Matrix (Fin l) (Fin (Module.finrank K R)) K :=
    fun x k => (b k : Fin l → K) x
  have hb : LinearIndependent K B.col := by
    change LinearIndependent K (R.subtype ∘ b)
    exact b.linearIndependent.map' R.subtype (Submodule.ker_subtype R)
  have hs : Submodule.span K (Set.range U.col) =
      Submodule.span K (Set.range B.col) := by
    rw [← Matrix.range_mulVecLin]
    change R = Submodule.span K (Set.range B.col)
    have hm := congrArg (Submodule.map R.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hm
    symm
    have hc : B.col = R.subtype ∘ b := by rfl
    rw [hc]
    rw [← Set.range_comp] at hm
    exact hm
  have hdim : Module.finrank K R ≤ i := by
    simpa [R] using LinearMap.finrank_range_le U.mulVecLin
  refine ⟨Module.finrank K R, B, hdim, hb, hs, ?_⟩
  exact zoomSet_eq_of_source_span_eq U B V (M₀ * B) X Y M₀ hV rfl hs

theorem colIndicator_eq_zero_of_dependent_image {n l r : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K))) (M : Matrix (Fin n) (Fin l) K)
    (B : Matrix (Fin l) (Fin r) K) (V : Matrix (Fin n) (Fin r) K)
    (hB : LinearIndependent K B.col) (hV : ¬ LinearIndependent K V.col)
    (hMB : M * B = V) : colIndicator l 𝓛 M = 0 := by
  by_cases hrank : Matrix.rank M = l
  · have hsum := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hkerdim : Module.finrank K M.mulVecLin.ker = 0 := by
      have hrange : Module.finrank K M.mulVecLin.range = l := by
        rw [Matrix.finrank_range_mulVecLin]; exact hrank
      simpa [Module.finrank_fintype_fun_eq_card, hrange] using hsum
    have hker : M.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp hkerdim
    have hli : LinearIndependent K (fun k => M.mulVec (B.col k)) := by
      exact hB.map' M.mulVecLin hker
    have hliV : LinearIndependent K V.col := by
      rw [← hMB]
      have hcol : (M * B).col = (fun k => M.mulVec (B.col k)) := by
        funext k
        ext x
        rfl
      rw [hcol]
      exact hli
    exact (hV hliV).elim
  · exact colIndicator_eq_zero_of_rank_ne 𝓛 M hrank

theorem exists_right_equiv_of_range_eq {m n : ℕ}
    (Y Z : Matrix (Fin m) (Fin n) K)
    (hrange : Y.mulVecLin.range = Z.mulVecLin.range) :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin n → K),
      ∀ x, Y.mulVecLin (e x) = Z.mulVecLin x := by
  obtain ⟨CY, hCY⟩ := (Y.mulVecLin.ker).exists_isCompl
  obtain ⟨CZ, hCZ⟩ := (Z.mulVecLin.ker).exists_isCompl
  let ey := LinearMap.kerComplementEquivRange Y.mulVecLin hCY.symm
  let ez := LinearMap.kerComplementEquivRange Z.mulVecLin hCZ.symm
  have hkerdim : Module.finrank K Y.mulVecLin.ker =
      Module.finrank K Z.mulVecLin.ker := by
    have hy := Y.mulVecLin.finrank_range_add_finrank_ker
    have hz := Z.mulVecLin.finrank_range_add_finrank_ker
    rw [hrange] at hy
    omega
  let ek : Y.mulVecLin.ker ≃ₗ[K] Z.mulVecLin.ker :=
    LinearEquiv.ofFinrankEq _ _ hkerdim
  let er : Z.mulVecLin.range ≃ₗ[K] Y.mulVecLin.range := LinearEquiv.ofEq _ _ hrange.symm
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hCZ).symm.trans
      ((ek.symm.prodCongr ((ez.trans er).trans ey.symm)).trans
        (Submodule.prodEquivOfIsCompl _ _ hCY)), ?_⟩
  intro x
  obtain ⟨⟨k, c⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hCZ).surjective x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.prodCongr_apply, Submodule.coe_prodEquivOfIsCompl', map_add]
  have hk : Y.mulVecLin (ek.symm k) = 0 := (ek.symm k).property
  have hk' : Z.mulVecLin k = 0 := k.property
  rw [hk, hk', zero_add, zero_add]
  have hc := congrArg (fun z : Y.mulVecLin.range => (z : Fin m → K))
    (ey.apply_symm_apply (er (ez c)))
  exact hc

theorem exists_right_matrix_of_range_eq {m n : ℕ}
    (Y Z : Matrix (Fin m) (Fin n) K)
    (hrange : Y.mulVecLin.range = Z.mulVecLin.range) :
    ∃ A : Matrix (Fin n) (Fin n) K, IsUnit A.det ∧ Y * A = Z := by
  obtain ⟨e, he⟩ := exists_right_equiv_of_range_eq Y Z hrange
  let A : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.toLinearMap
  have hdet : IsUnit A.det := by
    unfold A
    rw [LinearMap.det_toMatrix']
    exact e.isUnit_det'
  refine ⟨A, hdet, ?_⟩
  have hmul : ∀ x : Fin n → K, (Y * A).mulVec x = Z.mulVec x := by
    intro x
    rw [← Matrix.mulVec_mulVec]
    dsimp only [A]
    rw [LinearMap.toMatrix'_mulVec]
    exact he x
  ext i j
  have hx := congrFun (hmul (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hx

/-- The average of the indicator of `[v | N]` over the fiber `{N | X * N = Y}` depends only on the
range of `Y`: it is the same for any `Z` with the same range. -/
theorem avgOn_fixedPrefixConcat_eq_of_range_eq {n a b j : ℕ}
    (𝓛 : Set (Submodule K (Fin n → K)))
    (v : Matrix (Fin n) (Fin a) K) (X : Matrix (Fin j) (Fin n) K)
    (Y Z : Matrix (Fin j) (Fin b) K)
    (hrange : Y.mulVecLin.range = Z.mulVecLin.range) :
    EKL.avgOn (Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Y))
        (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) =
      EKL.avgOn (Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Z))
        (fun N => colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) := by
  obtain ⟨A, hA, hYA⟩ := exists_right_matrix_of_range_eq Y Z hrange
  let e : Matrix (Fin n) (Fin b) K ≃ Matrix (Fin n) (Fin b) K :=
    { toFun := fun N => N * A
      invFun := fun N => N * A⁻¹
      left_inv := by
        intro N
        change (N * A) * A⁻¹ = N
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
      right_inv := by
        intro N
        change (N * A⁻¹) * A = N
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.mul_one] }
  have hst : ∀ N,
      N ∈ Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Y) ↔
        e N ∈ Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Z) := by
    intro N
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hN
      dsimp [e]
      rw [← Matrix.mul_assoc, hN, hYA]
    · intro hN
      have hh := congrArg (fun M => M * A⁻¹) hN
      dsimp [e] at hh
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one] at hh
      calc
        X * N = Z * A⁻¹ := hh
        _ = (Y * A) * A⁻¹ := by rw [hYA]
        _ = Y := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
  have hfg : ∀ N,
      colIndicator (a + b) 𝓛 (fixedPrefixConcat v (e N)) =
        colIndicator (a + b) 𝓛 (fixedPrefixConcat v N) := by
    intro N
    dsimp [e]
    exact colIndicator_fixedPrefixConcat_rightChange 𝓛 v N A hA
  unfold EKL.avgOn
  have hsum :
      (∑ N ∈ Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Y),
        colIndicator (a + b) 𝓛 (fixedPrefixConcat v N)) =
        ∑ N ∈ Finset.univ.filter (fun N : Matrix (Fin n) (Fin b) K => X * N = Z),
          colIndicator (a + b) 𝓛 (fixedPrefixConcat v N) := by
    exact Finset.sum_equiv e hst (fun N _ => (hfg N).symm)
  rw [hsum, Finset.card_equiv e hst]

end Grassmann.MZ
