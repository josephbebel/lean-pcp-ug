import PCP.MRLowDegree.Section4.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Base change commutes with intersection (Moshkovitz–Raz, Proposition 4.5)

Proposition 4.5 of Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*)
states that scalar extension along the subfield embedding `K → F` commutes with intersection
of `K`-rational direction spaces: for `K`-submodules `V₁, V₂ ⊆ K^m`,

  `span_F(embed '' V₁) ⊓ span_F(embed '' V₂) = span_F(embed '' (V₁ ⊓ V₂))`,

i.e. `(V₁ ⊗ F) ∩ (V₂ ⊗ F) = (V₁ ∩ V₂) ⊗ F`. This is used for Proposition 4.6 (closure of
represented flats under intersection). The inclusion `⊇` is elementary; `⊆` is the real
content.

This file proves the equality `baseChangeSpan_inf_eq`, whose `≤` half `baseChangeSpan_inf_le`
is used by `directionFSubmodule_inf_eq_span_image_directionSubmodule_inf`. Every `K`-submodule
is the kernel of a matrix (`exists_matrix_ker_eq`), and base change of the kernel of a matrix
is the kernel of the embedded matrix (`baseChangeSpan_ker_eq_ker_map`): one inclusion is
elementary, and the `F`-dimensions agree by rank–nullity and `finrank_baseChangeSpan`.
Applying this to the matrix stacking the defining matrices of `V₁` and `V₂`, whose kernel is
`V₁ ⊓ V₂`, gives the equality.

`embeddedSubfieldVector : (Fin m → K) → (Fin m → F)` is the coordinatewise embedding
(`PCP.MRLowDegree.Section4.Coordinates`); `embeddedSubfieldVectorₗ` is its `K`-linear version
(`PCP.MRLowDegree.Section4.Uniformity`).
-/

namespace PCP.MRLowDegree
section

open scoped BigOperators

open Matrix

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The `F`-linear base change of a `K`-submodule `V ⊆ K^m`: the `F`-span of the
coordinatewise embedding of `V`. -/
def baseChangeSpan {m : ℕ} (V : Submodule K (Fin m → K)) : Submodule F (Fin m → F) :=
  Submodule.span F (embeddedSubfieldVector (K := K) (F := F) '' (V : Set (Fin m → K)))

/-- The embedded image of a `K`-submodule lands in its base change. -/
theorem embeddedSubfieldVector_mem_baseChangeSpan {m : ℕ} {V : Submodule K (Fin m → K)}
    {u : Fin m → K} (hu : u ∈ V) :
    embeddedSubfieldVector (K := K) (F := F) u ∈ baseChangeSpan (F := F) V :=
  Submodule.subset_span ⟨u, hu, rfl⟩

/-- If a set `s` of `K`-vectors spans `V`, then the embedded `s` spans the base
change of `V`. -/
theorem baseChangeSpan_eq_span_image_of_span_eq {m : ℕ}
    {V : Submodule K (Fin m → K)} {s : Set (Fin m → K)}
    (hs : Submodule.span K s = V) :
    baseChangeSpan (F := F) V =
      Submodule.span F (embeddedSubfieldVector (K := K) (F := F) '' s) := by
  apply le_antisymm
  · rw [baseChangeSpan, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, ← hs] at hu
    rw [SetLike.mem_coe]
    induction hu using Submodule.span_induction with
    | mem v hv => exact Submodule.subset_span ⟨v, hv, rfl⟩
    | zero => rw [embeddedSubfieldVector_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [embeddedSubfieldVector_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
        rw [embeddedSubfieldVector_smul]; exact Submodule.smul_mem _ _ ha
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact embeddedSubfieldVector_mem_baseChangeSpan (by rw [← hs]; exact Submodule.subset_span hu)

/-- General-index span-image transport: the `F`-span of the embedding of the
`K`-span of `s` equals the `F`-span of the embedding of `s`. -/
theorem span_image_algebraMap_span_eq {ν : Type*} [Fintype ν]
    (s : Set (ν → K)) :
    Submodule.span F
        ((fun x : ν → K => fun j => algebraMap K F (x j)) ''
          (Submodule.span K s : Set (ν → K))) =
      Submodule.span F ((fun x : ν → K => fun j => algebraMap K F (x j)) '' s) := by
  have hemb_add : ∀ x y : ν → K, (fun j => algebraMap K F ((x + y) j)) =
      (fun j => algebraMap K F (x j)) + (fun j => algebraMap K F (y j)) := by
    intro x y; ext j; simp
  have hemb_smul : ∀ (c : K) (x : ν → K), (fun j => algebraMap K F ((c • x) j)) =
      (algebraMap K F c) • (fun j => algebraMap K F (x j)) := by
    intro c x; ext j; simp
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe] at hu
    rw [SetLike.mem_coe]
    induction hu using Submodule.span_induction with
    | mem v hv => exact Submodule.subset_span ⟨v, hv, rfl⟩
    | zero => show (fun j => algebraMap K F ((0 : ν → K) j)) ∈ _
              simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
        show (fun j => algebraMap K F ((x + y) j)) ∈ _
        rw [hemb_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
        show (fun j => algebraMap K F ((c • x) j)) ∈ _
        rw [hemb_smul]; exact Submodule.smul_mem _ _ hx
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.subset_span ⟨u, Submodule.subset_span hu, rfl⟩

/-- **Dimension of a base-changed span, general index.**  For a finite index `ν` and a
`K`-submodule `R ⊆ (ν → K)`, the `F`-dimension of the `F`-span of the coordinatewise embedding
of `R` equals the `K`-dimension of `R`. -/
theorem finrank_span_image_algebraMap {ν : Type*} [Fintype ν] [DecidableEq ν]
    (R : Submodule K (ν → K)) :
    Module.finrank F
        (Submodule.span F ((fun x : ν → K => fun j => algebraMap K F (x j)) '' (R : Set (ν → K)))) =
      Module.finrank K R := by
  classical
  set d := Module.finrank K R with hd
  let b : Module.Basis (Fin d) K R := Module.finBasis K R
  let g : Fin d → (ν → F) := fun i => fun j => algebraMap K F ((b i : ν → K) j)
  have hbli : LinearIndependent K (fun i => (b i : ν → K)) :=
    b.linearIndependent.map' R.subtype (by simp [Submodule.ker_subtype])
  have hli : LinearIndependent F g :=
    (linearIndependent_algebraMap_comp_iff (R := K) (S := F)
      (v := fun i => (b i : ν → K))).2 hbli
  have hspan_basis : Submodule.span K (Set.range fun i => (b i : ν → K)) = R := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (b i).2
    · intro x hx
      have hxs : (⟨x, hx⟩ : R) ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hxs ⊢
      obtain ⟨c, hc⟩ := hxs
      exact ⟨c, by have := congrArg (Submodule.subtype R) hc; simpa using this⟩
  have hspan_eq :
      Submodule.span F ((fun x : ν → K => fun j => algebraMap K F (x j)) '' (R : Set (ν → K))) =
        Submodule.span F (Set.range g) := by
    rw [← hspan_basis, span_image_algebraMap_span_eq (F := F), ← Set.range_comp]
    rfl
  rw [hspan_eq, finrank_span_eq_card hli]
  simp [hd]

/-- Base change preserves the `F`-dimension of a `K`-submodule of `K^m`:
`finrank_F (V ⊗ F) = finrank_K V`. -/
theorem finrank_baseChangeSpan {m : ℕ} (V : Submodule K (Fin m → K)) :
    Module.finrank F (baseChangeSpan (F := F) V) = Module.finrank K V := by
  rw [baseChangeSpan]
  exact finrank_span_image_algebraMap (F := F) V

/-- Base change preserves the dimension of the kernel of a `K`-linear map given
by a matrix: `finrank_F ker(embed M) = finrank_K ker M`.  Proved by rank–nullity
together with the equality of range dimensions (base change preserves the
`F`-dimension of the column span). -/
theorem finrank_ker_mulVecLin_map {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι (Fin m) K) :
    Module.finrank F (LinearMap.ker (Matrix.mulVecLin (M.map (algebraMap K F)))) =
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin M)) := by
  have hrnF := LinearMap.finrank_range_add_finrank_ker
    (f := Matrix.mulVecLin (M.map (algebraMap K F)))
  have hrnK := LinearMap.finrank_range_add_finrank_ker (f := Matrix.mulVecLin M)
  have hrange :
      Module.finrank F (LinearMap.range (Matrix.mulVecLin (M.map (algebraMap K F)))) =
        Module.finrank K (LinearMap.range (Matrix.mulVecLin M)) := by
    -- range of `embed M` = `F`-span of embedded columns = base change of (range M)
    have hcol : (M.map (algebraMap K F)).col =
        (fun x : ι → K => fun j => algebraMap K F (x j)) ∘ M.col := by
      funext j i
      simp [Function.comp, Matrix.col, Matrix.map_apply]
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, hcol, Set.range_comp,
      ← span_image_algebraMap_span_eq (F := F) (Set.range M.col),
      finrank_span_image_algebraMap (F := F)]
  have hambF : Module.finrank F (Fin m → F) = m := by simp
  have hambK : Module.finrank K (Fin m → K) = m := by simp
  omega

/-- The embedded kernel of a matrix lands in the kernel of the base-changed
matrix (the easy `≤` inclusion). -/
theorem baseChangeSpan_ker_le_ker_map {m : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix ι (Fin m) K) :
    baseChangeSpan (F := F) (LinearMap.ker (Matrix.mulVecLin M)) ≤
      LinearMap.ker (Matrix.mulVecLin (M.map (algebraMap K F))) := by
  rw [baseChangeSpan, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hu ⊢
  rw [Matrix.mulVecLin_apply] at hu ⊢
  -- (embed M) *ᵥ (embed u) = embed (M *ᵥ u) = embed 0 = 0
  have hpush : (M.map (algebraMap K F)) *ᵥ embeddedSubfieldVector (K := K) (F := F) u =
      (fun i => algebraMap K F ((M *ᵥ u) i)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, embeddedSubfieldVector, map_sum, map_mul]
  rw [hpush, hu]
  ext i; simp

/-- **Base change of a kernel.**  The base change of the kernel of a `K`-matrix map equals
the kernel of the coordinatewise base-changed map: `(ker M) ⊗ F = ker(embed M)`. Proved from
the inclusion `baseChangeSpan_ker_le_ker_map` and equality of `F`-dimensions
(`finrank_ker_mulVecLin_map`, `finrank_baseChangeSpan`). -/
theorem baseChangeSpan_ker_eq_ker_map {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι (Fin m) K) :
    baseChangeSpan (F := F) (LinearMap.ker (Matrix.mulVecLin M)) =
      LinearMap.ker (Matrix.mulVecLin (M.map (algebraMap K F))) := by
  refine Submodule.eq_of_le_of_finrank_eq (baseChangeSpan_ker_le_ker_map M) ?_
  rw [finrank_baseChangeSpan, finrank_ker_mulVecLin_map]

/-- Every `K`-submodule of `K^m` is the kernel of a matrix map. -/
theorem exists_matrix_ker_eq {m : ℕ} (V : Submodule K (Fin m → K)) :
    ∃ M : Matrix (Fin m) (Fin m) K, LinearMap.ker (Matrix.mulVecLin M) = V := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  refine ⟨LinearMap.toMatrix' (W.subtype ∘ₗ W.projectionOnto V hW.symm), ?_⟩
  have hmv : (LinearMap.toMatrix' (W.subtype ∘ₗ W.projectionOnto V hW.symm)).mulVecLin =
      (W.subtype ∘ₗ W.projectionOnto V hW.symm) := by
    ext x
    simp [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [hmv, LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
    Submodule.ker_projectionOnto]

/-- The kernel of the matrix obtained by stacking the rows of `M₁` over `M₂` is
the meet of the two individual kernels. -/
theorem ker_mulVecLin_fromRows {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) K) :
    LinearMap.ker (Matrix.mulVecLin (Matrix.fromRows M₁ M₂)) =
      LinearMap.ker (Matrix.mulVecLin M₁) ⊓ LinearMap.ker (Matrix.mulVecLin M₂) := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply,
    Matrix.fromRows_mulVec]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i; exact congrFun h (Sum.inl i)
    · ext i; exact congrFun h (Sum.inr i)
  · rintro ⟨h₁, h₂⟩
    ext k
    cases k with
    | inl i => exact congrFun h₁ i
    | inr i => exact congrFun h₂ i

/-- Embedding a stacked matrix is the stack of the embedded matrices. -/
theorem map_fromRows {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) K) :
    (Matrix.fromRows M₁ M₂).map (algebraMap K F) =
      Matrix.fromRows (M₁.map (algebraMap K F)) (M₂.map (algebraMap K F)) := by
  ext k j
  cases k with
  | inl i =>
      simp [Matrix.fromRows, Matrix.map_apply]
      rfl
  | inr i =>
      simp [Matrix.fromRows, Matrix.map_apply]
      rfl

/-- **Proposition 4.5 (base change commutes with intersection).**  Scalar extension along
`K → F` commutes with intersection of `K`-submodules of `K^m`:

  `baseChangeSpan V₁ ⊓ baseChangeSpan V₂ = baseChangeSpan (V₁ ⊓ V₂)`.

Proved with `baseChangeSpan_ker_eq_ker_map` applied to the stacked defining matrix of
`V₁ ⊓ V₂`. -/
theorem baseChangeSpan_inf_eq {m : ℕ} (V₁ V₂ : Submodule K (Fin m → K)) :
    baseChangeSpan (F := F) V₁ ⊓ baseChangeSpan (F := F) V₂ =
      baseChangeSpan (F := F) (V₁ ⊓ V₂) := by
  obtain ⟨M₁, hM₁⟩ := exists_matrix_ker_eq V₁
  obtain ⟨M₂, hM₂⟩ := exists_matrix_ker_eq V₂
  -- left side: meet of the two base-changed kernels
  have hlhs :
      baseChangeSpan (F := F) V₁ ⊓ baseChangeSpan (F := F) V₂ =
        LinearMap.ker (Matrix.mulVecLin (Matrix.fromRows
          (M₁.map (algebraMap K F)) (M₂.map (algebraMap K F)))) := by
    rw [← hM₁, ← hM₂, baseChangeSpan_ker_eq_ker_map, baseChangeSpan_ker_eq_ker_map,
      ker_mulVecLin_fromRows]
  -- right side: base change of the stacked kernel = the same base-changed kernel
  have hrhs :
      baseChangeSpan (F := F) (V₁ ⊓ V₂) =
        LinearMap.ker (Matrix.mulVecLin (Matrix.fromRows
          (M₁.map (algebraMap K F)) (M₂.map (algebraMap K F)))) := by
    rw [← hM₁, ← hM₂, ← ker_mulVecLin_fromRows, baseChangeSpan_ker_eq_ker_map, map_fromRows]
  rw [hlhs, hrhs]

/-- The `≤` half of Proposition 4.5:
`baseChangeSpan V₁ ⊓ baseChangeSpan V₂ ≤ baseChangeSpan (V₁ ⊓ V₂)`, used by
`directionFSubmodule_inf_eq_span_image_directionSubmodule_inf`. -/
theorem baseChangeSpan_inf_le {m : ℕ} (V₁ V₂ : Submodule K (Fin m → K)) :
    baseChangeSpan (F := F) V₁ ⊓ baseChangeSpan (F := F) V₂ ≤
      baseChangeSpan (F := F) (V₁ ⊓ V₂) :=
  (baseChangeSpan_inf_eq V₁ V₂).le

end

end
end PCP.MRLowDegree
