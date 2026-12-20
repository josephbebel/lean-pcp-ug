import Grassmann.BilinearForms.ProjectionFromTail
import Grassmann.BilinearForms.Localization.RowSliceFourier
import Grassmann.BilinearForms.Stage24.ImprovedFinalAssembly

/-!
# Fourier projection onto a two-dimensional row subspace

This file proves the spectral-concentration step of the localization argument for general `p`.
An injective matrix `U : F₂² → F₂ᵖ` represents a two-dimensional row subspace.  The projection
`twoRowSpectralProjection g U` keeps exactly the matrix frequencies of the form `U B`; it is the
conditional expectation of `g` on the fibers of the sketch `T ↦ Uᵀ T`, and Parseval identifies its
squared error with the Fourier mass outside the subspace.

Rounding this projection to a sign and applying the two-row robust theorem to the rounded sketch
gives a generalized cross on `F₂^{p×q}` within
`(tail + escape) / 2 + 300 · (2 · escape + 4 · tail)^{1/4}` of `g`, where `tail` is the high-rank
Fourier mass and `escape` the rank-one mass outside the subspace
(`exists_cross_hammingDistance_le_of_twoRowSpectralConcentration`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Frequencies whose column space lies in the range of the two-row map `U`. -/
def twoRowFrequencySupport {p q : ℕ} (U : InjectiveTwoRowMap p) :
    Finset (MatrixSpace p q) :=
  Finset.univ.filter (fun A ↦ ∃ B : MatrixSpace 2 q, U.1 * B = A)

/-- The Fourier projection onto frequencies supported on the row plane represented by `U`. -/
def twoRowSpectralProjection {p q : ℕ} (g : MatrixSpace p q → ℝ)
    (U : InjectiveTwoRowMap p) : MatrixSpace p q → ℝ :=
  fun T ↦ ∑ A ∈ twoRowFrequencySupport U,
    matrixFourierCoeff g A * matrixCharacter A T

/-- The `2 × q` row sketch associated to the chosen row plane. -/
def twoRowSketch {p q : ℕ} (U : InjectiveTwoRowMap p)
    (T : MatrixSpace p q) : MatrixSpace 2 q :=
  U.1.transpose * T

/-- The two-row sketch as a linear map. -/
def twoRowSketchLinear {p q : ℕ} (U : InjectiveTwoRowMap p) :
    MatrixSpace p q →ₗ[F2] MatrixSpace 2 q where
  toFun := twoRowSketch U
  map_add' T S := by
    ext i j
    simp [twoRowSketch, Matrix.mul_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    ext i j
    simp only [twoRowSketch, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [RingHom.id_apply]
    ring

@[simp] theorem twoRowSketchLinear_apply {p q : ℕ} (U : InjectiveTwoRowMap p)
    (T : MatrixSpace p q) :
    twoRowSketchLinear U T = twoRowSketch U T := by
  rfl

/-- The sketch map associated with an injective two-row map is surjective. -/
theorem twoRowSketch_surjective {p q : ℕ} (U : InjectiveTwoRowMap p) :
    Function.Surjective (twoRowSketch (q := q) U) := by
  have hrankTranspose : U.1.transpose.rank = 2 := by
    rw [(Matrix.mulVec_injective_iff.mp U.2).rank_matrix]
    simp
  have hrange : LinearMap.range U.1.transpose.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, hrankTranspose, Module.finrank_fintype_fun_eq_card]
    simp
  have hsurj : Function.Surjective U.1.transpose.mulVecLin :=
    LinearMap.range_eq_top.mp hrange
  intro Z
  choose c hc using fun j ↦ hsurj (Z.col j)
  let T : MatrixSpace p q := fun i j ↦ c j i
  refine ⟨T, ?_⟩
  ext i j
  have hij := congrFun (hc j) i
  calc
    twoRowSketch U T i j = Matrix.vecMul (c j) U.1 i := by
      unfold twoRowSketch
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro x _
      simp [T, mul_comm]
    _ = Z i j := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, Matrix.col] using hij

/-- Uniform measure pushes forward to uniform measure under the surjective
two-row sketch. -/
theorem avg_comp_twoRowSketch {p q : ℕ} (U : InjectiveTwoRowMap p)
    (h : MatrixSpace 2 q → ℝ) :
    Probability.avg (fun T ↦ h (twoRowSketch U T)) = Probability.avg h := by
  exact Grassmann.avg_comp_surjective_linearMap
    (twoRowSketchLinear U) (twoRowSketch_surjective U) h

/-- Uniform conditional average over a fiber of the two-row sketch. -/
def conditionalTwoRowAverage {p q : ℕ} (U : InjectiveTwoRowMap p)
    (g : MatrixSpace p q → ℝ) (Z : MatrixSpace 2 q) : ℝ :=
  Probability.avg (fun T : {T : MatrixSpace p q // twoRowSketch U T = Z} ↦ g T.1)

/-- Real embedding of a Boolean matrix function. -/
def signRealMatrixFunction {p q : ℕ} (g : MatrixSpace p q → Sign) :
    MatrixSpace p q → ℝ :=
  fun T ↦ ((g T : Sign) : ℝ)

/-- The rank-one Fourier mass escaping the row plane represented by `U`: the sum of the squared
coefficients at rank-one frequencies not of the form `U B`. -/
def twoRowRankOneEscapeMass {p q : ℕ} (g : MatrixSpace p q → ℝ)
    (U : InjectiveTwoRowMap p) : ℝ :=
  ∑ A : MatrixSpace p q with
    A.rank = 1 ∧ A ∉ twoRowFrequencySupport U,
      (matrixFourierCoeff g A) ^ 2

/-- The escaping rank-one Fourier mass is nonnegative. -/
theorem twoRowRankOneEscapeMass_nonneg {p q : ℕ} (g : MatrixSpace p q → ℝ)
    (U : InjectiveTwoRowMap p) :
    0 ≤ twoRowRankOneEscapeMass g U := by
  unfold twoRowRankOneEscapeMass
  positivity

/-- The zero frequency belongs to every two-row frequency support. -/
theorem zero_mem_twoRowFrequencySupport {p q : ℕ} (U : InjectiveTwoRowMap p) :
    (0 : MatrixSpace p q) ∈ twoRowFrequencySupport U := by
  unfold twoRowFrequencySupport
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, ?_⟩⟩
  simp

/-- Every frequency obtained by lifting a two-row frequency lies in the
chosen row-plane support. -/
theorem mul_mem_twoRowFrequencySupport {p q : ℕ} (U : InjectiveTwoRowMap p)
    (B : MatrixSpace 2 q) :
    U.1 * B ∈ twoRowFrequencySupport U := by
  unfold twoRowFrequencySupport
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨B, rfl⟩⟩

/-- Pairing a lifted frequency with an ambient matrix is the same as pairing
the local frequency with the two-row sketch. -/
theorem frobeniusPairing_mul_twoRowMap {p q : ℕ} (U : InjectiveTwoRowMap p)
    (B : MatrixSpace 2 q) (T : MatrixSpace p q) :
    frobeniusPairing (U.1 * B) T = frobeniusPairing B (twoRowSketch U T) := by
  calc
    frobeniusPairing (U.1 * B) T = frobeniusPairing T (U.1 * B) :=
      frobeniusPairing_comm _ _
    _ = frobeniusPairing (U.1.transpose * T) B :=
      frobeniusPairing_mul_left T U.1 B
    _ = frobeniusPairing B (twoRowSketch U T) := by
      rw [frobeniusPairing_comm]
      rfl

/-- Characters at lifted frequencies factor exactly through the two-row sketch. -/
theorem matrixCharacter_mul_twoRowMap {p q : ℕ} (U : InjectiveTwoRowMap p)
    (B : MatrixSpace 2 q) (T : MatrixSpace p q) :
    matrixCharacter (U.1 * B) T = matrixCharacter B (twoRowSketch U T) := by
  simp [matrixCharacter, frobeniusPairing_mul_twoRowMap]

/-- Left multiplication by an injective two-row map is injective on matrix
frequencies. -/
theorem mul_left_injective_of_injectiveTwoRowMap {p q : ℕ}
    (U : InjectiveTwoRowMap p) :
    Function.Injective (fun B : MatrixSpace 2 q ↦ U.1 * B) := by
  intro B C hBC
  ext i j
  have hcol : columnReadout U.1 (B.col j) = columnReadout U.1 (C.col j) := by
    ext k
    exact congrFun (congrFun hBC k) j
  exact congrFun (U.2 hcol) i

/-- Injective left multiplication preserves matrix rank. -/
theorem rank_mul_injectiveTwoRowMap {p q : ℕ} (U : InjectiveTwoRowMap p)
    (B : MatrixSpace 2 q) :
    (U.1 * B).rank = B.rank := by
  have hinj : Function.Injective U.1.mulVecLin := by
    intro x y hxy
    exact U.2 hxy
  have hker : LinearMap.ker (U.1.mulVecLin.comp B.mulVecLin) =
      LinearMap.ker B.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro hx
      apply hinj
      simpa using hx
    · intro hx
      simp [hx]
  have hcomp := (U.1.mulVecLin.comp B.mulVecLin).finrank_range_add_finrank_ker
  have hbase := B.mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at hcomp
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul]
  omega

/-- Supported ambient frequencies are canonically the local `2 × q`
frequencies once a basis `U` of the row plane is fixed. -/
def twoRowFrequencyEquiv {p q : ℕ} (U : InjectiveTwoRowMap p) :
    MatrixSpace 2 q ≃ {A : MatrixSpace p q // A ∈ twoRowFrequencySupport U} where
  toFun B := ⟨U.1 * B, mul_mem_twoRowFrequencySupport U B⟩
  invFun A := Classical.choose (Finset.mem_filter.mp A.2).2
  left_inv B := by
    apply mul_left_injective_of_injectiveTwoRowMap U
    exact Classical.choose_spec
      (Finset.mem_filter.mp (mul_mem_twoRowFrequencySupport U B)).2
  right_inv A := by
    apply Subtype.ext
    exact Classical.choose_spec (Finset.mem_filter.mp A.2).2

/-- The local function on the `2 × q` sketch whose lift is the spectral
projection. -/
def twoRowSpectralProjectionLocal {p q : ℕ} (g : MatrixSpace p q → ℝ)
    (U : InjectiveTwoRowMap p) : MatrixSpace 2 q → ℝ :=
  fun Z ↦ ∑ B : MatrixSpace 2 q,
    matrixFourierCoeff g (U.1 * B) * matrixCharacter B Z

/-- The local Fourier coefficients are exactly the ambient coefficients at
the corresponding supported frequencies. -/
theorem matrixFourierCoeff_twoRowSpectralProjectionLocal {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p)
    (B : MatrixSpace 2 q) :
    matrixFourierCoeff (twoRowSpectralProjectionLocal g U) B =
      matrixFourierCoeff g (U.1 * B) := by
  unfold twoRowSpectralProjectionLocal
  rw [matrixFourierCoeff_sum]
  simp only [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  simp

/-- The local high-rank tail is the square mass of supported ambient
frequencies whose corresponding local frequency has rank at least two. -/
theorem highRankTail_twoRowSpectralProjectionLocal {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p) :
    highRankTail (twoRowSpectralProjectionLocal g U) =
      ∑ B : MatrixSpace 2 q with 2 ≤ B.rank,
        (matrixFourierCoeff g (U.1 * B)) ^ 2 := by
  unfold highRankTail
  apply Finset.sum_congr rfl
  intro B _
  rw [matrixFourierCoeff_twoRowSpectralProjectionLocal]

/-- Passing to the two-row sketch cannot increase the high-rank Fourier tail: the local function
`twoRowSpectralProjectionLocal g U` has high-rank tail at most that of `g`. -/
theorem highRankTail_twoRowSpectralProjectionLocal_le {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p) :
    highRankTail (twoRowSpectralProjectionLocal g U) ≤ highRankTail g := by
  rw [highRankTail_twoRowSpectralProjectionLocal]
  unfold highRankTail
  let e : MatrixSpace 2 q ↪ MatrixSpace p q :=
    ⟨fun B ↦ U.1 * B, mul_left_injective_of_injectiveTwoRowMap U⟩
  change (∑ B ∈ Finset.univ.filter (fun B : MatrixSpace 2 q ↦ 2 ≤ B.rank),
      (matrixFourierCoeff g (e B)) ^ 2) ≤
    ∑ A ∈ Finset.univ.filter (fun A : MatrixSpace p q ↦ 2 ≤ A.rank),
      (matrixFourierCoeff g A) ^ 2
  rw [← Finset.sum_map
    (Finset.univ.filter (fun B : MatrixSpace 2 q ↦ 2 ≤ B.rank)) e
    (fun A ↦ (matrixFourierCoeff g A) ^ 2)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro A hA
    rcases Finset.mem_map.mp hA with ⟨B, hB, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    change 2 ≤ (U.1 * B).rank
    rw [rank_mul_injectiveTwoRowMap]
    exact hB
  · intro A _ _
    positivity

/-- The ambient spectral projection is exactly the lift of its local Fourier
function along the two-row sketch. -/
theorem twoRowSpectralProjection_eq_local_sketch {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p) (T : MatrixSpace p q) :
    twoRowSpectralProjection g U T =
      twoRowSpectralProjectionLocal g U (twoRowSketch U T) := by
  unfold twoRowSpectralProjection twoRowSpectralProjectionLocal
  let e := twoRowFrequencyEquiv (p := p) (q := q) U
  let f : {A : MatrixSpace p q // A ∈ twoRowFrequencySupport U} → ℝ :=
    fun A ↦ matrixFourierCoeff g A.1 * matrixCharacter A.1 T
  calc
    (∑ A ∈ twoRowFrequencySupport U,
        matrixFourierCoeff g A * matrixCharacter A T) =
        ∑ A : {A : MatrixSpace p q // A ∈ twoRowFrequencySupport U},
          matrixFourierCoeff g A.1 * matrixCharacter A.1 T := by
      rw [← Finset.sum_attach, Finset.attach_eq_univ]
    _ = ∑ A, f A := by
      rfl
    _ = ∑ B : MatrixSpace 2 q, f (e B) := by
      exact (Equiv.sum_comp e f).symm
    _ = ∑ B : MatrixSpace 2 q,
        matrixFourierCoeff g (U.1 * B) *
          matrixCharacter B (twoRowSketch U T) := by
      apply Finset.sum_congr rfl
      intro B _
      change matrixFourierCoeff g (U.1 * B) * matrixCharacter (U.1 * B) T =
        matrixFourierCoeff g (U.1 * B) * matrixCharacter B (twoRowSketch U T)
      rw [matrixCharacter_mul_twoRowMap]

/-- In particular, the spectral projection is constant on every fiber of the
two-row sketch. -/
theorem twoRowSpectralProjection_eq_of_sketch_eq {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p)
    {T S : MatrixSpace p q} (hTS : twoRowSketch U T = twoRowSketch U S) :
    twoRowSpectralProjection g U T = twoRowSpectralProjection g U S := by
  rw [twoRowSpectralProjection_eq_local_sketch,
    twoRowSpectralProjection_eq_local_sketch, hTS]

/-- A matrix over `F₂` with rank zero is the zero matrix. -/
theorem matrix_eq_zero_of_rank_eq_zero {p q : ℕ} (A : MatrixSpace p q)
    (hA : A.rank = 0) :
    A = 0 := by
  have hspan : Submodule.span F2 (Set.range A.col) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [Matrix.finrank_span_range_col]
    exact hA
  ext i j
  have hcol : A.col j = 0 := by
    apply (Submodule.mem_bot F2).mp
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self j)
  exact congrFun hcol i

/-- A frequency outside a two-row support has positive rank. -/
theorem rank_pos_of_not_mem_twoRowFrequencySupport {p q : ℕ}
    (U : InjectiveTwoRowMap p) (A : MatrixSpace p q)
    (hA : A ∉ twoRowFrequencySupport U) :
    0 < A.rank := by
  by_contra hrank
  have hrankZero : A.rank = 0 := by omega
  rw [matrix_eq_zero_of_rank_eq_zero A hrankZero] at hA
  exact hA (zero_mem_twoRowFrequencySupport U)

/-- The projection retains precisely the Fourier coefficients in the chosen
two-row frequency support. -/
theorem matrixFourierCoeff_twoRowSpectralProjection {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p)
    (A : MatrixSpace p q) :
    matrixFourierCoeff (twoRowSpectralProjection g U) A =
      if A ∈ twoRowFrequencySupport U then matrixFourierCoeff g A else 0 := by
  unfold twoRowSpectralProjection
  exact matrixFourierCoeff_finset_characterSum
    (twoRowFrequencySupport U) (matrixFourierCoeff g) A

/-- The residual has zero Fourier coefficient at every frequency supported
on the chosen row plane. -/
theorem matrixFourierCoeff_sub_twoRowSpectralProjection_eq_zero {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p)
    (A : MatrixSpace p q) (hA : A ∈ twoRowFrequencySupport U) :
    matrixFourierCoeff (fun T ↦ g T - twoRowSpectralProjection g U T) A = 0 := by
  rw [matrixFourierCoeff_sub, matrixFourierCoeff_twoRowSpectralProjection]
  simp [hA]

/-- The spectral residual is orthogonal to every function of the chosen
two-row sketch.  This is the defining Hilbert-space property of the
conditional expectation onto functions of the sketch. -/
theorem avg_sub_twoRowSpectralProjection_mul_sketch_eq_zero {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p)
    (h : MatrixSpace 2 q → ℝ) :
    Probability.avg (fun T ↦
      (g T - twoRowSpectralProjection g U T) * h (twoRowSketch U T)) = 0 := by
  rw [show (fun T ↦
      (g T - twoRowSpectralProjection g U T) * h (twoRowSketch U T)) =
      fun T ↦ ∑ B : MatrixSpace 2 q,
        matrixFourierCoeff h B *
          ((g T - twoRowSpectralProjection g U T) * matrixCharacter (U.1 * B) T) by
    funext T
    rw [matrixFourier_inversion h (twoRowSketch U T)]
    simp_rw [← matrixCharacter_mul_twoRowMap U]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    ring]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_eq_zero
  intro B _
  rw [Probability.avg_mul_left]
  change matrixFourierCoeff h B *
    matrixFourierCoeff (fun T ↦ g T - twoRowSpectralProjection g U T) (U.1 * B) = 0
  rw [matrixFourierCoeff_sub_twoRowSpectralProjection_eq_zero]
  · ring
  · exact mul_mem_twoRowFrequencySupport U B

/-- Orthogonality against a sketch-fiber indicator says that the spectral
residual has sum zero on each individual fiber. -/
theorem sum_sub_twoRowSpectralProjection_fiber_eq_zero {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p) (Z : MatrixSpace 2 q) :
    ∑ T : {T : MatrixSpace p q // twoRowSketch U T = Z},
      (g T.1 - twoRowSpectralProjection g U T.1) = 0 := by
  let indicator : MatrixSpace 2 q → ℝ := fun Z' ↦ if Z' = Z then 1 else 0
  have horth := avg_sub_twoRowSpectralProjection_mul_sketch_eq_zero g U indicator
  unfold Probability.avg at horth
  have hcard : (Fintype.card (MatrixSpace p q) : ℝ) ≠ 0 := by
    positivity
  have hsum : (∑ T : MatrixSpace p q,
      (g T - twoRowSpectralProjection g U T) * indicator (twoRowSketch U T)) = 0 := by
    exact (div_eq_zero_iff.mp horth).resolve_right hcard
  have hfilter : ∑ T ∈ Finset.univ.filter (fun T : MatrixSpace p q ↦
      twoRowSketch U T = Z),
      (g T - twoRowSpectralProjection g U T) = 0 := by
    rw [← hsum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hT : twoRowSketch U T = Z
    · simp [indicator, hT]
    · simp [indicator, hT]
  calc
    (∑ T : {T : MatrixSpace p q // twoRowSketch U T = Z},
        (g T.1 - twoRowSpectralProjection g U T.1)) =
        ∑ T ∈ Finset.univ.filter (fun T : MatrixSpace p q ↦
          twoRowSketch U T = Z),
          (g T - twoRowSpectralProjection g U T) := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      have huniv : Finset.subtype (fun T : MatrixSpace p q ↦ twoRowSketch U T = Z)
          Finset.univ =
          (Finset.univ : Finset {T : MatrixSpace p q // twoRowSketch U T = Z}) := by
        ext S
        simp
      rw [huniv]
    _ = 0 := hfilter

/-- The Fourier projection is the conditional expectation on every two-row sketch fiber. -/
theorem conditionalTwoRowAverage_eq_twoRowSpectralProjection {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p) (T : MatrixSpace p q) :
    conditionalTwoRowAverage U g (twoRowSketch U T) =
      twoRowSpectralProjection g U T := by
  let fiber := {S : MatrixSpace p q // twoRowSketch U S = twoRowSketch U T}
  let base : fiber := ⟨T, rfl⟩
  let : Nonempty fiber := ⟨base⟩
  have hresidual : Probability.avg (fun S : fiber ↦
      g S.1 - twoRowSpectralProjection g U S.1) = 0 := by
    unfold Probability.avg
    rw [sum_sub_twoRowSpectralProjection_fiber_eq_zero]
    simp
  have hprojection : Probability.avg (fun S : fiber ↦
      twoRowSpectralProjection g U S.1) = twoRowSpectralProjection g U T := by
    calc
      Probability.avg (fun S : fiber ↦ twoRowSpectralProjection g U S.1) =
          Probability.avg (fun _ : fiber ↦ twoRowSpectralProjection g U T) := by
        apply Probability.avg_eq_of_const
        intro S
        exact twoRowSpectralProjection_eq_of_sketch_eq g U S.2
      _ = twoRowSpectralProjection g U T := Probability.avg_const _
  unfold conditionalTwoRowAverage
  rw [show (fun S : fiber ↦ g S.1) = fun S ↦
      (g S.1 - twoRowSpectralProjection g U S.1) +
        twoRowSpectralProjection g U S.1 by
    funext S
    ring]
  rw [Probability.avg_add, hresidual, hprojection, zero_add]

/-- A spectral projection of a Boolean function takes values in `[-1,1]`,
because it is a conditional average. -/
theorem abs_twoRowSpectralProjection_sign_le_one {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) (T : MatrixSpace p q) :
    |twoRowSpectralProjection (signRealMatrixFunction g) U T| ≤ 1 := by
  rw [← conditionalTwoRowAverage_eq_twoRowSpectralProjection]
  let fiber := {S : MatrixSpace p q // twoRowSketch U S = twoRowSketch U T}
  let base : fiber := ⟨T, rfl⟩
  let : Nonempty fiber := ⟨base⟩
  apply le_trans (Probability.abs_avg_le_avg_abs
    (fun S : fiber ↦ signRealMatrixFunction g S.1))
  calc
    Probability.avg (fun S : fiber ↦ |signRealMatrixFunction g S.1|) =
        Probability.avg (fun _ : fiber ↦ (1 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro S
      exact Sign.abs_coe (g S.1)
    _ = 1 := Probability.avg_const 1
    _ ≤ 1 := le_rfl

/-- Boolean rounding of the local two-row spectral projection. -/
def twoRowRoundedProjectionLocal {p q : ℕ} (g : MatrixSpace p q → Sign)
    (U : InjectiveTwoRowMap p) : MatrixSpace 2 q → Sign :=
  fun Z ↦ roundSign (twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z)

/-- The lifted Boolean rounding depends only on the two-row sketch. -/
def twoRowRoundedProjection {p q : ℕ} (g : MatrixSpace p q → Sign)
    (U : InjectiveTwoRowMap p) : MatrixSpace p q → Sign :=
  fun T ↦ twoRowRoundedProjectionLocal g U (twoRowSketch U T)

/-- Multiplication by the nearest sign turns a real number into its absolute value. -/
theorem roundSign_coe_mul_self_eq_abs (r : ℝ) :
    ((roundSign r : Sign) : ℝ) * r = |r| := by
  by_cases hr : 0 ≤ r
  · simp [roundSign, hr, abs_of_nonneg hr]
  · have hrneg : r < 0 := lt_of_not_ge hr
    simp [roundSign, hr, abs_of_neg hrneg]

/-- The disagreement indicator of two signs is their normalized correlation deficit. -/
theorem signDisagreementIndicator_eq (a b : Sign) :
    (if a = b then (0 : ℝ) else 1) =
      (1 - ((a : ℝ) * (b : ℝ))) / 2 := by
  rcases a.2 with ha | ha <;> rcases b.2 with hb | hb
  · have hab : a = b := Subtype.ext (ha.trans hb.symm)
    simp [hab, hb]
  · have hab : a ≠ b := by
      intro h
      have := congrArg (fun z : Sign ↦ (z : ℝ)) h
      rw [ha, hb] at this
      norm_num at this
    simp [hab, ha, hb]
  · have hab : a ≠ b := by
      intro h
      have := congrArg (fun z : Sign ↦ (z : ℝ)) h
      rw [ha, hb] at this
      norm_num at this
    simp [hab, ha, hb]
  · have hab : a = b := Subtype.ext (ha.trans hb.symm)
    simp [hab, hb]

/-- The real sign of the local projection is also the pointwise sign of the
ambient spectral projection. -/
theorem twoRowRoundedProjection_eq_roundSign {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) (T : MatrixSpace p q) :
    twoRowRoundedProjection g U T =
      roundSign (twoRowSpectralProjection (signRealMatrixFunction g) U T) := by
  unfold twoRowRoundedProjection twoRowRoundedProjectionLocal
  rw [twoRowSpectralProjection_eq_local_sketch]

/-- The local spectral projection is bounded on every sketch value. -/
theorem abs_twoRowSpectralProjectionLocal_sign_le_one {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) (Z : MatrixSpace 2 q) :
    |twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z| ≤ 1 := by
  rcases twoRowSketch_surjective U Z with ⟨T, hT⟩
  rw [← hT]
  rw [← twoRowSpectralProjection_eq_local_sketch]
  exact abs_twoRowSpectralProjection_sign_le_one g U T

/-- The Boolean function and its spectral projection have the same
correlation with the rounded sketch function. -/
theorem avg_sign_mul_twoRowRoundedProjection_eq_projection_mul {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    Probability.avg (fun T ↦
      signRealMatrixFunction g T * ((twoRowRoundedProjection g U T : Sign) : ℝ)) =
    Probability.avg (fun T ↦ twoRowSpectralProjection (signRealMatrixFunction g) U T *
      ((twoRowRoundedProjection g U T : Sign) : ℝ)) := by
  let h : MatrixSpace 2 q → ℝ := fun Z ↦
    ((twoRowRoundedProjectionLocal g U Z : Sign) : ℝ)
  have horth := avg_sub_twoRowSpectralProjection_mul_sketch_eq_zero
    (signRealMatrixFunction g) U h
  rw [show (fun T ↦
      (signRealMatrixFunction g T -
        twoRowSpectralProjection (signRealMatrixFunction g) U T) *
          h (twoRowSketch U T)) =
      fun T ↦ signRealMatrixFunction g T *
          ((twoRowRoundedProjection g U T : Sign) : ℝ) -
        twoRowSpectralProjection (signRealMatrixFunction g) U T *
          ((twoRowRoundedProjection g U T : Sign) : ℝ) by
    funext T
    unfold h twoRowRoundedProjection
    ring] at horth
  rw [Probability.avg_sub] at horth
  exact sub_eq_zero.mp horth

/-- The rounded correlation with the projection is its average absolute value. -/
theorem avg_projection_mul_twoRowRoundedProjection_eq_avg_abs {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    Probability.avg (fun T ↦ twoRowSpectralProjection (signRealMatrixFunction g) U T *
      ((twoRowRoundedProjection g U T : Sign) : ℝ)) =
    Probability.avg (fun T ↦
      |twoRowSpectralProjection (signRealMatrixFunction g) U T|) := by
  apply Probability.avg_eq_of_const
  intro T
  rw [twoRowRoundedProjection_eq_roundSign]
  rw [mul_comm]
  exact roundSign_coe_mul_self_eq_abs _

/-- Pythagoras for the Boolean function and its conditional expectation. -/
theorem avg_sq_sub_twoRowSpectralProjection_sign_eq_avg_one_sub_sq {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    Probability.avg (fun T ↦
      (signRealMatrixFunction g T -
        twoRowSpectralProjection (signRealMatrixFunction g) U T) ^ 2) =
    Probability.avg (fun T ↦
      1 - twoRowSpectralProjection (signRealMatrixFunction g) U T ^ 2) := by
  let F := twoRowSpectralProjectionLocal (signRealMatrixFunction g) U
  have horth := avg_sub_twoRowSpectralProjection_mul_sketch_eq_zero
    (signRealMatrixFunction g) U F
  rw [show (fun T ↦
      (signRealMatrixFunction g T -
        twoRowSpectralProjection (signRealMatrixFunction g) U T) *
          F (twoRowSketch U T)) =
      fun T ↦
        (signRealMatrixFunction g T -
          twoRowSpectralProjection (signRealMatrixFunction g) U T) *
            twoRowSpectralProjection (signRealMatrixFunction g) U T by
    funext T
    rw [twoRowSpectralProjection_eq_local_sketch]] at horth
  calc
    Probability.avg (fun T ↦
        (signRealMatrixFunction g T -
          twoRowSpectralProjection (signRealMatrixFunction g) U T) ^ 2) =
        Probability.avg (fun T ↦
          (1 - twoRowSpectralProjection (signRealMatrixFunction g) U T ^ 2) -
            2 * ((signRealMatrixFunction g T -
              twoRowSpectralProjection (signRealMatrixFunction g) U T) *
                twoRowSpectralProjection (signRealMatrixFunction g) U T)) := by
      apply Probability.avg_eq_of_const
      intro T
      rcases (g T).2 with hg | hg <;>
        simp [signRealMatrixFunction, hg] <;> ring
    _ = Probability.avg (fun T ↦
          1 - twoRowSpectralProjection (signRealMatrixFunction g) U T ^ 2) -
        2 * Probability.avg (fun T ↦
          (signRealMatrixFunction g T -
            twoRowSpectralProjection (signRealMatrixFunction g) U T) *
              twoRowSpectralProjection (signRealMatrixFunction g) U T) := by
      rw [Probability.avg_sub, Probability.avg_mul_left]
    _ = Probability.avg (fun T ↦
        1 - twoRowSpectralProjection (signRealMatrixFunction g) U T ^ 2) := by
      rw [horth]
      ring

/-- The local rounded Boolean function is within the global
projection error of the local conditional expectation in squared `L²`. -/
theorem avg_sq_twoRowRoundedProjectionLocal_sub_spectralProjectionLocal_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    Probability.avg (fun Z ↦
      (signRealMatrixFunction (twoRowRoundedProjectionLocal g U) Z -
        twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z) ^ 2) ≤
    Probability.avg (fun T ↦
      (signRealMatrixFunction g T -
        twoRowSpectralProjection (signRealMatrixFunction g) U T) ^ 2) := by
  calc
    Probability.avg (fun Z ↦
        (signRealMatrixFunction (twoRowRoundedProjectionLocal g U) Z -
          twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z) ^ 2) ≤
        Probability.avg (fun Z ↦
          1 - twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z ^ 2) := by
      apply Probability.avg_le_avg
      intro Z
      let r := twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z
      have habsNonneg : 0 ≤ |r| := abs_nonneg _
      have habsLe : |r| ≤ 1 := abs_twoRowSpectralProjectionLocal_sign_le_one g U Z
      have hmul : ((roundSign r : Sign) : ℝ) * r = |r| :=
        roundSign_coe_mul_self_eq_abs r
      have hsignSq : (((roundSign r : Sign) : ℝ)) ^ 2 = 1 := by
        rw [← sq_abs, Sign.abs_coe]
        norm_num
      have hrSq := sq_abs r
      change ((((roundSign r : Sign) : ℝ)) - r) ^ 2 ≤ 1 - r ^ 2
      nlinarith [mul_nonneg habsNonneg (sub_nonneg.mpr habsLe)]
    _ = Probability.avg (fun T ↦
        1 - twoRowSpectralProjection (signRealMatrixFunction g) U T ^ 2) := by
      rw [← avg_comp_twoRowSketch U]
      apply Probability.avg_eq_of_const
      intro T
      rw [twoRowSpectralProjection_eq_local_sketch]
    _ = Probability.avg (fun T ↦
        (signRealMatrixFunction g T -
          twoRowSpectralProjection (signRealMatrixFunction g) U T) ^ 2) :=
      (avg_sq_sub_twoRowSpectralProjection_sign_eq_avg_one_sub_sq g U).symm

/-- The high-rank Fourier tail is bounded by the full squared `L²` norm. -/
theorem highRankTail_le_avg_sq {p q : ℕ} (f : MatrixSpace p q → ℝ) :
    highRankTail f ≤ Probability.avg (fun T ↦ f T ^ 2) := by
  rw [matrixFourier_parseval]
  unfold highRankTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro A hA
    exact Finset.mem_univ A
  · intro A _ _
    positivity

/-- Squared Fourier tails obey the elementary two-term triangle bound. -/
theorem highRankTail_add_le_two_mul {p q : ℕ}
    (f h : MatrixSpace p q → ℝ) :
    highRankTail (fun T ↦ f T + h T) ≤
      2 * highRankTail f + 2 * highRankTail h := by
  unfold highRankTail
  simp_rw [matrixFourierCoeff_add]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  nlinarith [sq_nonneg (matrixFourierCoeff f A - matrixFourierCoeff h A)]

/-- Exact correlation formula for rounding the conditional expectation. -/
theorem hammingDistance_twoRowRoundedProjection_eq_half_avg_one_sub_abs {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    hammingDistance g (twoRowRoundedProjection g U) =
      (1 / 2 : ℝ) * Probability.avg (fun T ↦
        1 - |twoRowSpectralProjection (signRealMatrixFunction g) U T|) := by
  have hcorr : Probability.avg (fun T ↦
      signRealMatrixFunction g T * ((twoRowRoundedProjection g U T : Sign) : ℝ)) =
      Probability.avg (fun T ↦
        |twoRowSpectralProjection (signRealMatrixFunction g) U T|) :=
    (avg_sign_mul_twoRowRoundedProjection_eq_projection_mul g U).trans
      (avg_projection_mul_twoRowRoundedProjection_eq_avg_abs g U)
  unfold hammingDistance
  rw [show (fun T ↦ if g T = twoRowRoundedProjection g U T then (0 : ℝ) else 1) =
      fun T ↦ (1 / 2 : ℝ) *
        (1 - signRealMatrixFunction g T *
          ((twoRowRoundedProjection g U T : Sign) : ℝ)) by
    funext T
    rw [signDisagreementIndicator_eq]
    unfold signRealMatrixFunction
    ring]
  rw [Probability.avg_mul_left, Probability.avg_sub, Probability.avg_const, hcorr]
  rw [Probability.avg_sub, Probability.avg_const]

/-- Rounding the conditional expectation costs at most half
of its squared projection error. -/
theorem hammingDistance_twoRowRoundedProjection_le_half_projection_error {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    hammingDistance g (twoRowRoundedProjection g U) ≤
      (1 / 2 : ℝ) * Probability.avg (fun T ↦
        (signRealMatrixFunction g T -
          twoRowSpectralProjection (signRealMatrixFunction g) U T) ^ 2) := by
  rw [hammingDistance_twoRowRoundedProjection_eq_half_avg_one_sub_abs]
  rw [avg_sq_sub_twoRowSpectralProjection_sign_eq_avg_one_sub_sq]
  apply mul_le_mul_of_nonneg_left
  · apply Probability.avg_le_avg
    intro T
    have habsNonneg : 0 ≤
        |twoRowSpectralProjection (signRealMatrixFunction g) U T| := abs_nonneg _
    have habsLe : |twoRowSpectralProjection (signRealMatrixFunction g) U T| ≤ 1 :=
      abs_twoRowSpectralProjection_sign_le_one g U T
    nlinarith [mul_nonneg habsNonneg (sub_nonneg.mpr habsLe),
      sq_abs (twoRowSpectralProjection (signRealMatrixFunction g) U T)]
  · norm_num

/-- Parseval identifies the squared projection error with all Fourier mass
outside the chosen row plane. -/
theorem avg_sq_sub_twoRowSpectralProjection_eq {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p) :
    Probability.avg (fun T ↦ (g T - twoRowSpectralProjection g U T) ^ 2) =
      ∑ A : MatrixSpace p q with A ∉ twoRowFrequencySupport U,
        (matrixFourierCoeff g A) ^ 2 := by
  rw [matrixFourier_parseval]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  rw [matrixFourierCoeff_sub, matrixFourierCoeff_twoRowSpectralProjection]
  by_cases hA : A ∈ twoRowFrequencySupport U
  · simp [hA]
  · simp [hA]

/-- Fourier mass outside a chosen row plane is bounded by
the global high-rank tail plus the escaping rank-one mass. -/
theorem avg_sq_sub_twoRowSpectralProjection_le_tail_add_escape {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (U : InjectiveTwoRowMap p) :
    Probability.avg (fun T ↦ (g T - twoRowSpectralProjection g U T) ^ 2) ≤
      highRankTail g + twoRowRankOneEscapeMass g U := by
  rw [avg_sq_sub_twoRowSpectralProjection_eq]
  unfold highRankTail twoRowRankOneEscapeMass
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  by_cases hsupport : A ∈ twoRowFrequencySupport U
  · simp only [hsupport, not_true_eq_false, ite_false]
    split_ifs <;> positivity
  · have hrankPos := rank_pos_of_not_mem_twoRowFrequencySupport U A hsupport
    by_cases hhigh : 2 ≤ A.rank
    · have hnotOne : A.rank ≠ 1 := by omega
      simp [hsupport, hhigh, hnotOne]
    · have hrankOne : A.rank = 1 := by omega
      simp [hsupport, hrankOne]

/-- The rounded local Boolean function has high-rank tail at most twice the escaping rank-one
mass plus four times the global high-rank tail. -/
theorem highRankTail_twoRowRoundedProjectionLocal_le_escape_add_tail {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    highRankTail (signRealMatrixFunction (twoRowRoundedProjectionLocal g U)) ≤
      2 * twoRowRankOneEscapeMass (signRealMatrixFunction g) U +
        4 * highRankTail (signRealMatrixFunction g) := by
  let error : MatrixSpace 2 q → ℝ := fun Z ↦
    signRealMatrixFunction (twoRowRoundedProjectionLocal g U) Z -
      twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z
  have hdecomp : signRealMatrixFunction (twoRowRoundedProjectionLocal g U) =
      fun Z ↦ error Z + twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z := by
    funext Z
    unfold error
    ring
  calc
    highRankTail (signRealMatrixFunction (twoRowRoundedProjectionLocal g U)) =
        highRankTail (fun Z ↦
          error Z + twoRowSpectralProjectionLocal (signRealMatrixFunction g) U Z) := by
      rw [hdecomp]
    _ ≤ 2 * highRankTail error +
        2 * highRankTail
          (twoRowSpectralProjectionLocal (signRealMatrixFunction g) U) :=
      highRankTail_add_le_two_mul error _
    _ ≤ 2 * Probability.avg (fun Z ↦ error Z ^ 2) +
        2 * highRankTail
          (twoRowSpectralProjectionLocal (signRealMatrixFunction g) U) := by
      gcongr
      exact highRankTail_le_avg_sq error
    _ ≤ 2 * Probability.avg (fun T ↦
          (signRealMatrixFunction g T -
            twoRowSpectralProjection (signRealMatrixFunction g) U T) ^ 2) +
        2 * highRankTail (signRealMatrixFunction g) := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left
        · exact avg_sq_twoRowRoundedProjectionLocal_sub_spectralProjectionLocal_le g U
        · norm_num
      · apply mul_le_mul_of_nonneg_left
        · exact highRankTail_twoRowSpectralProjectionLocal_le
            (signRealMatrixFunction g) U
        · norm_num
    _ ≤ 2 * (highRankTail (signRealMatrixFunction g) +
          twoRowRankOneEscapeMass (signRealMatrixFunction g) U) +
        2 * highRankTail (signRealMatrixFunction g) := by
      gcongr
      exact avg_sq_sub_twoRowSpectralProjection_le_tail_add_escape
        (signRealMatrixFunction g) U
    _ = 2 * twoRowRankOneEscapeMass (signRealMatrixFunction g) U +
        4 * highRankTail (signRealMatrixFunction g) := by
      ring

/-- The rounded two-row projection is within `(tail + escape) / 2` of `g` in Hamming distance,
where `tail` is the high-rank tail of `g` and `escape` its rank-one mass outside the row plane. -/
theorem hammingDistance_twoRowRoundedProjection_le_tail_add_escape_div_two {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    hammingDistance g (twoRowRoundedProjection g U) ≤
      (highRankTail (signRealMatrixFunction g) +
        twoRowRankOneEscapeMass (signRealMatrixFunction g) U) / 2 := by
  calc
    hammingDistance g (twoRowRoundedProjection g U) ≤
        (1 / 2 : ℝ) * Probability.avg (fun T ↦
          (signRealMatrixFunction g T -
            twoRowSpectralProjection (signRealMatrixFunction g) U T) ^ 2) :=
      hammingDistance_twoRowRoundedProjection_le_half_projection_error g U
    _ ≤ (1 / 2 : ℝ) *
        (highRankTail (signRealMatrixFunction g) +
          twoRowRankOneEscapeMass (signRealMatrixFunction g) U) := by
      apply mul_le_mul_of_nonneg_left
      · exact avg_sq_sub_twoRowSpectralProjection_le_tail_add_escape
          (signRealMatrixFunction g) U
      · norm_num
    _ = (highRankTail (signRealMatrixFunction g) +
        twoRowRankOneEscapeMass (signRealMatrixFunction g) U) / 2 := by
      ring

/-- Lift a local row direction through the chosen injective two-row map. -/
def twoRowVectorLift {p : ℕ} (U : InjectiveTwoRowMap p) (u : Fin 2 → F2) :
    Fin p → F2 :=
  columnReadout U.1 u

/-- A nonzero local row direction remains nonzero after lifting. -/
theorem twoRowVectorLift_ne_zero {p : ℕ} (U : InjectiveTwoRowMap p)
    {u : Fin 2 → F2} (hu : u ≠ 0) :
    twoRowVectorLift U u ≠ 0 := by
  intro hlift
  apply hu
  apply U.2
  rw [show columnReadout U.1 u = 0 by simpa [twoRowVectorLift] using hlift]
  simp [columnReadout]

/-- Row readout commutes with lifting through the two-row sketch. -/
theorem rowReadout_twoRowSketch {p q : ℕ} (U : InjectiveTwoRowMap p)
    (u : Fin 2 → F2) (T : MatrixSpace p q) :
    rowReadout u (twoRowSketch U T) = rowReadout (twoRowVectorLift U u) T := by
  unfold rowReadout twoRowSketch twoRowVectorLift columnReadout
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]

/-- Column readout commutes with the two-row sketch. -/
theorem columnReadout_twoRowSketch {p q : ℕ} (U : InjectiveTwoRowMap p)
    (v : Fin q → F2) (T : MatrixSpace p q) :
    columnReadout (twoRowSketch U T) v =
      columnReadout U.1.transpose (columnReadout T v) := by
  unfold columnReadout twoRowSketch
  rw [Matrix.mulVec_mulVec]

/-- Lift an exact generalized cross on the two-row sketch to an exact ambient
generalized cross. -/
def Cross.liftTwoRowMap {p q : ℕ} (U : InjectiveTwoRowMap p) :
    Cross 2 q → Cross p q
  | .rowSketch u φ => .rowSketch (twoRowVectorLift U u) φ
  | .columnSketch v ψ =>
      .columnSketch v (fun x ↦ ψ (columnReadout U.1.transpose x))
  | .mixedCross u v hu hv σ φ ψ =>
      .mixedCross (twoRowVectorLift U u) v (twoRowVectorLift_ne_zero U hu) hv σ φ
        (fun x ↦ ψ (columnReadout U.1.transpose x))

/-- Evaluation of a lifted cross is evaluation of the local cross on the
two-row sketch. -/
theorem Cross.liftTwoRowMap_apply {p q : ℕ} (U : InjectiveTwoRowMap p)
    (G : Cross 2 q) (T : MatrixSpace p q) :
    G.liftTwoRowMap U T = G (twoRowSketch U T) := by
  cases G with
  | rowSketch u φ =>
      simp [Cross.liftTwoRowMap, rowReadout_twoRowSketch]
  | columnSketch v ψ =>
      simp [Cross.liftTwoRowMap, columnReadout_twoRowSketch]
  | mixedCross u v hu hv σ φ ψ =>
      simp only [Cross.liftTwoRowMap, Cross.eval]
      rw [rowReadout_twoRowSketch, columnReadout_twoRowSketch]

/-- Hamming distance is preserved when both local functions are lifted along
the uniform two-row sketch. -/
theorem hammingDistance_twoRowRoundedProjection_liftTwoRowMap {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) (G : Cross 2 q) :
    hammingDistance (twoRowRoundedProjection g U) (fun T ↦ G.liftTwoRowMap U T) =
      hammingDistance (twoRowRoundedProjectionLocal g U) (fun Z ↦ G Z) := by
  unfold hammingDistance
  rw [show (fun T ↦
      if twoRowRoundedProjection g U T = G.liftTwoRowMap U T then (0 : ℝ) else 1) =
      fun T ↦
        (if twoRowRoundedProjectionLocal g U (twoRowSketch U T) =
          G (twoRowSketch U T) then (0 : ℝ) else 1) by
    funext T
    unfold twoRowRoundedProjection
    rw [Cross.liftTwoRowMap_apply]]
  exact avg_comp_twoRowSketch (q := q) U (fun Z : MatrixSpace 2 q ↦
    if twoRowRoundedProjectionLocal g U Z = G Z then (0 : ℝ) else 1)

/-- Two-plane spectral concentration gives a generalized cross: for every injective two-row map `U`
there is a cross within `(tail + escape) / 2 + 300 · (2 · escape + 4 · tail)^{1/4}` of `g`, obtained
by lifting the two-row robust theorem applied to the rounded sketch. -/
theorem exists_cross_hammingDistance_le_of_twoRowSpectralConcentration {p q : ℕ}
    (g : MatrixSpace p q → Sign) (U : InjectiveTwoRowMap p) :
    ∃ H : Cross p q,
      hammingDistance g (fun T ↦ H T) ≤
        (highRankTail (signRealMatrixFunction g) +
          twoRowRankOneEscapeMass (signRealMatrixFunction g) U) / 2 +
        300 * Real.sqrt (Real.sqrt
          (2 * twoRowRankOneEscapeMass (signRealMatrixFunction g) U +
            4 * highRankTail (signRealMatrixFunction g))) := by
  let epsilon := 2 * twoRowRankOneEscapeMass (signRealMatrixFunction g) U +
    4 * highRankTail (signRealMatrixFunction g)
  have hepsilon : 0 ≤ epsilon := by
    unfold epsilon
    have hescape := twoRowRankOneEscapeMass_nonneg (signRealMatrixFunction g) U
    have htail := highRankTail_nonneg (signRealMatrixFunction g)
    positivity
  have hlocalTail :
      highRankTail (signRealMatrixFunction (twoRowRoundedProjectionLocal g U)) ≤
        epsilon := by
    exact highRankTail_twoRowRoundedProjectionLocal_le_escape_add_tail g U
  obtain ⟨G, hG⟩ := exists_cross_hammingDistance_le_stage24_improved
    (twoRowRoundedProjectionLocal g U) epsilon hepsilon hlocalTail
  refine ⟨G.liftTwoRowMap U, ?_⟩
  calc
    hammingDistance g (fun T ↦ G.liftTwoRowMap U T) ≤
        hammingDistance g (twoRowRoundedProjection g U) +
          hammingDistance (twoRowRoundedProjection g U)
            (fun T ↦ G.liftTwoRowMap U T) :=
      hammingDistance_triangle _ _ _
    _ = hammingDistance g (twoRowRoundedProjection g U) +
        hammingDistance (twoRowRoundedProjectionLocal g U) (fun Z ↦ G Z) := by
      rw [hammingDistance_twoRowRoundedProjection_liftTwoRowMap]
    _ ≤ (highRankTail (signRealMatrixFunction g) +
          twoRowRankOneEscapeMass (signRealMatrixFunction g) U) / 2 +
        300 * Real.sqrt (Real.sqrt epsilon) := by
      exact add_le_add
        (hammingDistance_twoRowRoundedProjection_le_tail_add_escape_div_two g U) hG
    _ = (highRankTail (signRealMatrixFunction g) +
          twoRowRankOneEscapeMass (signRealMatrixFunction g) U) / 2 +
        300 * Real.sqrt (Real.sqrt
          (2 * twoRowRankOneEscapeMass (signRealMatrixFunction g) U +
            4 * highRankTail (signRealMatrixFunction g))) := by
      rfl

end
end Grassmann.BilinearForms
