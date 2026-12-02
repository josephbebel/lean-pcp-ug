import UniqueGames.EldanMoshkovitz.Sphere.Law

/-!
# The unit normal of a hyperplane presented by an orthonormal frame

§6 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
works with a uniformly random hyperplane `Θ^⊥` and with the unit normal `θ` throughout;
`UniqueGames.EldanMoshkovitz.ConcentrationFinal`, by contrast, presents a random hyperplane by a
random orthonormal *frame* `A : Matrix (Fin m) (Fin n) ℝ` with
`m + 1 = n` (`IsUniformFrameLaw`), which avoids constructing a measure on a real Grassmannian.
Passing from one picture to the other uses two facts, both proved here:

* **every such frame has a unit normal**: `exists_unit_normal_of_lt` — this needs no hypothesis on
  `A` at all beyond `m < n`, since the kernel of `x ↦ A x` then has dimension `≥ 1`;
* **the row space of a co-isometry `A` with `m + 1 = n` is exactly `θ^⊥`**:
  `transpose_mul_self_eq_projPerpMatrix`, i.e. `Aᵀ A = P_{θ^⊥}`.  Equivalently
  `embed A (A x) = P_{θ^⊥} x` (`embed_mulVec_eq_projPerpMatrix_mulVec`): restricting to the row
  space of `A` and then re-embedding *is* orthogonal projection onto `θ^⊥`.

The second says the two ways of writing "restrict `f`
to the hyperplane" — as `f ∘ embed A` (a function on `ℝᵐ`) and as `f ∘ P_{θ^⊥}` (the `θ`-flat
extension `restrictPerp θ f` of `UniqueGames.EldanMoshkovitz.HyperplaneBarycenter`) — agree.

The proof of `Aᵀ A = P_{θ^⊥}` is a dimension count: both
`Aᵀ A` and `P_{θ^⊥}` are symmetric idempotents, and symmetric idempotents are equal only when
their ranges are, which is where `m + 1 = n` enters.  Concretely, `ker (x ↦ A x)` has dimension
`n − m = 1` (`A` is surjective because `A Aᵀ = 1`), so it *is* `span{θ}`, and the difference
vector `x − ⟨θ,x⟩θ − Aᵀ A x` — which lies in `ker A` and in `θ^⊥` — must vanish.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset Matrix

noncomputable section

variable {m n : ℕ}

/-! ## Existence of a unit normal -/

/-- The kernel of `x ↦ A x` is nontrivial whenever `m < n`. -/
lemma exists_ne_zero_mulVec_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) (hmn : m < n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  classical
  set L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin A with hL
  have hrk : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L)
      = Module.finrank ℝ (Fin n → ℝ) := LinearMap.finrank_range_add_finrank_ker L
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hm : Module.finrank ℝ (Fin m → ℝ) = m := by simp
  have hrange : Module.finrank ℝ (LinearMap.range L) ≤ m := by
    have := Submodule.finrank_le (LinearMap.range L)
    omega
  have hker : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hne : LinearMap.ker L ≠ ⊥ := by
    intro h
    rw [h] at hker
    simp at hker
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv0, hv⟩

/-- **Every frame `A : Matrix (Fin m) (Fin n) ℝ` with `m < n` has a unit normal.**  No hypothesis
on `A` is needed. -/
theorem exists_unit_normal_of_lt (A : Matrix (Fin m) (Fin n) ℝ) (hmn : m < n) :
    ∃ θ : Fin n → ℝ, θ ⬝ᵥ θ = 1 ∧ A *ᵥ θ = 0 := by
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_mulVec_eq_zero A hmn
  refine ⟨normalizePi v, dotProduct_self_normalizePi hv0, ?_⟩
  have : normalizePi v = (Real.sqrt (v ⬝ᵥ v))⁻¹ • v := rfl
  rw [this, Matrix.mulVec_smul, hv, smul_zero]

/-- The case used by Theorem 6.1: `m + 1 = n`. -/
theorem exists_unit_normal (A : Matrix (Fin m) (Fin n) ℝ) (hmn : m + 1 = n) :
    ∃ θ : Fin n → ℝ, θ ⬝ᵥ θ = 1 ∧ A *ᵥ θ = 0 :=
  exists_unit_normal_of_lt A (by omega)

/-! ## The kernel is exactly the span of the normal -/

/-- A co-isometry is surjective: `A Aᵀ = 1` exhibits a right inverse. -/
lemma surjective_mulVec_of_isCoIsometry {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A) :
    Function.Surjective (fun x : Fin n → ℝ => A *ᵥ x) := by
  intro y
  refine ⟨A.transpose *ᵥ y, ?_⟩
  show A *ᵥ (A.transpose *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- For a co-isometry with `m + 1 = n`, the kernel of `x ↦ A x` is one-dimensional. -/
lemma finrank_ker_mulVecLin {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (hmn : m + 1 = n) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 1 := by
  classical
  set L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.mulVecLin A with hL
  have hsurj : Function.Surjective L := surjective_mulVec_of_isCoIsometry hA
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrk : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L)
      = Module.finrank ℝ (Fin n → ℝ) := LinearMap.finrank_range_add_finrank_ker L
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  have hm : Module.finrank ℝ (LinearMap.range L) = m := by
    rw [hrange]
    simp
  omega

/-- **The kernel of `x ↦ A x` is `span{θ}`** for a co-isometry `A` with `m + 1 = n` and a unit
vector `θ` with `A θ = 0`. -/
theorem ker_mulVecLin_eq_span {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (hmn : m + 1 = n) {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0) :
    LinearMap.ker (Matrix.mulVecLin A) = Submodule.span ℝ {θ} := by
  have hθ0 : θ ≠ 0 := by
    intro h
    rw [h] at hθ
    simp [dotProduct] at hθ
  have hle : Submodule.span ℝ {θ} ≤ LinearMap.ker (Matrix.mulVecLin A) := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl
    simp [LinearMap.mem_ker, hAθ]
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({θ} : Set (Fin n → ℝ))) = 1 :=
    finrank_span_singleton hθ0
  have hkerdim : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 1 :=
    finrank_ker_mulVecLin hA hmn
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-! ## The row space of the frame is `θ^⊥` -/

/-- The vector identity `Aᵀ (A x) = x − ⟨θ,x⟩θ = P_{θ^⊥} x`. -/
theorem transpose_mulVec_mulVec_eq {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (hmn : m + 1 = n) {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (x : Fin n → ℝ) :
    A.transpose *ᵥ (A *ᵥ x) = projPerpMatrix θ *ᵥ x := by
  set y : Fin n → ℝ := projPerpMatrix θ *ᵥ x - A.transpose *ᵥ (A *ᵥ x) with hy
  have hPx : projPerpMatrix θ *ᵥ x = x - (θ ⬝ᵥ x) • θ := projPerpMatrix_mulVec θ x
  -- `y` lies in the kernel of `A`
  have hAy : A *ᵥ y = 0 := by
    have h1 : A *ᵥ (projPerpMatrix θ *ᵥ x) = A *ᵥ x := by
      rw [hPx, Matrix.mulVec_sub, Matrix.mulVec_smul, hAθ, smul_zero, sub_zero]
    have h2 : A *ᵥ (A.transpose *ᵥ (A *ᵥ x)) = A *ᵥ x := by
      rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    rw [hy, Matrix.mulVec_sub, h1, h2, sub_self]
  -- `y` is orthogonal to `θ`
  have hθy : θ ⬝ᵥ y = 0 := by
    have h1 : θ ⬝ᵥ (projPerpMatrix θ *ᵥ x) = 0 := by
      rw [hPx, dotProduct_sub, dotProduct_smul, hθ]
      simp [smul_eq_mul]
    have h2 : θ ⬝ᵥ (A.transpose *ᵥ (A *ᵥ x)) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hAθ, zero_dotProduct]
    rw [hy, dotProduct_sub, h1, h2, sub_self]
  -- hence `y ∈ span{θ}`, and pairing with `θ` shows the coefficient vanishes
  have hmem : y ∈ LinearMap.ker (Matrix.mulVecLin A) := by
    simpa [LinearMap.mem_ker] using hAy
  rw [ker_mulVecLin_eq_span hA hmn hθ hAθ, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c = 0 := by
    have := hθy
    rw [← hc] at this
    simpa [dotProduct_smul, hθ] using this
  have hy0 : y = 0 := by rw [← hc, hc0, zero_smul]
  have := hy0
  rw [hy, sub_eq_zero] at this
  exact this.symm

/-- **`Aᵀ A = P_{θ^⊥}`** — the row space of an `(n−1) × n` co-isometry is exactly `θ^⊥`. -/
theorem transpose_mul_self_eq_projPerpMatrix {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCoIsometry A) (hmn : m + 1 = n) {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (hAθ : A *ᵥ θ = 0) :
    A.transpose * A = projPerpMatrix θ := by
  ext i j
  have h := transpose_mulVec_mulVec_eq hA hmn hθ hAθ (Pi.single j (1 : ℝ))
  rw [Matrix.mulVec_mulVec] at h
  rw [mulVec_single_one, mulVec_single_one] at h
  exact congrFun h i

/-- **`embed A (A x) = P_{θ^⊥} x`.**  Restricting to the row space of `A` and re-embedding is
orthogonal projection onto `θ^⊥`; equivalently `restrictFun A f ∘ (A *ᵥ ·) = restrictPerp θ f`. -/
theorem embed_mulVec_eq_projPerpMatrix_mulVec {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCoIsometry A) (hmn : m + 1 = n) {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (hAθ : A *ᵥ θ = 0) (x : Fin n → ℝ) :
    embed A (A *ᵥ x) = projPerpMatrix θ *ᵥ x :=
  transpose_mulVec_mulVec_eq hA hmn hθ hAθ x

/-- The functional form: for any `f`, `(f ∘ embed A) ∘ (A *ᵥ ·) = f ∘ P_{θ^⊥}`, i.e.
`restrictFun A f (A x) = restrictPerp θ f x`. -/
theorem restrictFun_mulVec_eq {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (hmn : m + 1 = n) {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (hAθ : A *ᵥ θ = 0)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    restrictFun A f (A *ᵥ x) = f (projPerpMatrix θ *ᵥ x) := by
  rw [restrictFun_apply, embed_mulVec_eq_projPerpMatrix_mulVec hA hmn hθ hAθ]

end

end UniqueGames.EldanMoshkovitz
