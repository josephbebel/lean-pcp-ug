import Mathlib

/-!
# Ambient `𝔽₂`-coordinate spaces

Fei, Minzer and Wang, *On the Hardness of 4-to-1 Games with Perfect Completeness* (ECCC TR26-179),
work throughout with spaces `𝔽₂^E` for varying finite sets `E`, and Remark 4.6 of the paper fixes
the convention that for `E' ⊆ E` the space `𝔽₂^{E'}` is *always* viewed as a linear subspace of the
ambient `𝔽₂^E`.

We take that convention as the primitive: all vectors, functionals and bilinear forms live on one
ambient coordinate space `F2Vec ι`, and a subset `S : Finset ι` is represented by the idempotent
coordinate projection `coordProj S`.  "A functional on `𝔽₂^S`" becomes "an ambient functional
supported on `S`", and restriction becomes precomposition with `coordProj S`.

This keeps every question/answer type in the games of Sections 4-6 *non-dependent*, which is what
makes the `Fintype` instances required by `Games.Game` available uniformly.
-/

namespace Hardness.FourToOne

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ambient `𝔽₂`-vector space `𝔽₂^ι`. -/
abbrev F2Vec (ι : Type*) : Type _ := ι → ZMod 2

instance : Fintype (F2Vec ι) := inferInstanceAs (Fintype (ι → ZMod 2))

/-- The coordinate projection `𝔽₂^ι → 𝔽₂^ι` that zeroes every coordinate outside `S`. -/
def coordProj (S : Finset ι) : F2Vec ι →ₗ[ZMod 2] F2Vec ι where
  toFun x := fun i => if i ∈ S then x i else 0
  map_add' x y := by
    funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c x := by
    funext i; by_cases h : i ∈ S <;> simp [h]

@[simp] theorem coordProj_apply (S : Finset ι) (x : F2Vec ι) (i : ι) :
    coordProj S x i = if i ∈ S then x i else 0 := rfl

@[simp] theorem coordProj_univ (x : F2Vec ι) : coordProj (Finset.univ : Finset ι) x = x := by
  funext i; simp

theorem coordProj_idem (S : Finset ι) : (coordProj S).comp (coordProj S) = coordProj S := by
  ext x i; by_cases h : i ∈ S <;> simp [h]

@[simp] theorem coordProj_coordProj (S : Finset ι) (x : F2Vec ι) :
    coordProj S (coordProj S x) = coordProj S x := by
  have := coordProj_idem S
  exact congrArg (fun f => f x) this

theorem coordProj_comp_of_subset {S T : Finset ι} (h : S ⊆ T) (x : F2Vec ι) :
    coordProj S (coordProj T x) = coordProj S x := by
  funext i
  by_cases hi : i ∈ S
  · simp [hi, h hi]
  · simp [hi]

/-- The coordinate subspace `𝔽₂^S ⊆ 𝔽₂^ι`. -/
def coordSubspace (S : Finset ι) : Submodule (ZMod 2) (F2Vec ι) :=
  LinearMap.range (coordProj S)

theorem mem_coordSubspace_iff {S : Finset ι} {x : F2Vec ι} :
    x ∈ coordSubspace S ↔ ∀ i ∉ S, x i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi; simp [hi]
  · intro h
    refine ⟨x, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, h i hi]

theorem coordProj_mem (S : Finset ι) (x : F2Vec ι) : coordProj S x ∈ coordSubspace S :=
  ⟨x, rfl⟩

theorem coordProj_eq_self_iff {S : Finset ι} {x : F2Vec ι} :
    coordProj S x = x ↔ x ∈ coordSubspace S := by
  rw [mem_coordSubspace_iff]
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [hi] using this.symm
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, h i hi]

theorem coordSubspace_mono {S T : Finset ι} (h : S ⊆ T) :
    coordSubspace S ≤ coordSubspace T := by
  intro x hx
  rw [mem_coordSubspace_iff] at hx ⊢
  exact fun i hi => hx i (fun hiS => hi (h hiS))

/-- The coordinate subspace `𝔽₂^S` is canonically `S → 𝔽₂`. -/
def coordEquiv (S : Finset ι) :
    coordSubspace S ≃ₗ[ZMod 2] ({i // i ∈ S} → ZMod 2) where
  toFun x := fun i => (x : F2Vec ι) i.1
  map_add' x y := by funext i; rfl
  map_smul' c x := by funext i; rfl
  invFun y := ⟨fun i => if h : i ∈ S then y ⟨i, h⟩ else 0, by
    refine ⟨fun i => if h : i ∈ S then y ⟨i, h⟩ else 0, ?_⟩
    funext i
    by_cases h : i ∈ S <;> simp [coordProj, h]⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨z, rfl⟩ := hx
    ext i
    by_cases h : i ∈ S <;> simp [coordProj, h]
  right_inv y := by funext i; simp [i.2]

/-- `𝔽₂^S` has dimension `|S|`. -/
theorem finrank_coordSubspace (S : Finset ι) :
    Module.finrank (ZMod 2) (coordSubspace S) = S.card := by
  rw [(coordEquiv S).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp

/-! ## Functionals supported on a subset -/

/-- An ambient functional is *supported on* `S` when it only reads the coordinates in `S`.
This is the ambient encoding of "a linear functional `𝔽₂^S → 𝔽₂`". -/
def SupportedOn (S : Finset ι) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) : Prop :=
  f.comp (coordProj S) = f

theorem supportedOn_univ (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    SupportedOn (Finset.univ : Finset ι) f := by
  unfold SupportedOn; ext x; simp

/-- The restriction of an ambient functional to `𝔽₂^S`, again as an ambient functional (now
supported on `S`).  This is the ambient encoding of `f|_{𝔽₂^S}`. -/
def restrictFun (S : Finset ι) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    F2Vec ι →ₗ[ZMod 2] ZMod 2 :=
  f.comp (coordProj S)

theorem supportedOn_restrictFun (S : Finset ι) (f : F2Vec ι →ₗ[ZMod 2] ZMod 2) :
    SupportedOn S (restrictFun S f) := by
  unfold SupportedOn restrictFun
  rw [LinearMap.comp_assoc, coordProj_idem]

/-! ## Bilinear forms

`LinearMap.BilinForm (ZMod 2) (F2Vec ι)` is literally `F2Vec ι →ₗ F2Vec ι →ₗ ZMod 2`, so the
paper's map `T_f : V → V^*` of Section 3.1 *is* the bilinear form itself, and `rank f` is the
rank of that linear map. -/

/-- The paper's `T_f : V → V^*` (Section 3.1).  With mathlib's `BilinForm` this is the identity. -/
abbrev toLinDual (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    F2Vec ι →ₗ[ZMod 2] (F2Vec ι →ₗ[ZMod 2] ZMod 2) := f

/-- The rank of a bilinear form: the rank of `T_f`. -/
def bilinRank (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range f)

/-- Restriction of a bilinear form to `𝔽₂^S ⊗ 𝔽₂^S`, in the ambient encoding. -/
def restrictBilin (S : Finset ι) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) :
    LinearMap.BilinForm (ZMod 2) (F2Vec ι) :=
  f.compl₁₂ (coordProj S) (coordProj S)

@[simp] theorem restrictBilin_apply (S : Finset ι) (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι))
    (x y : F2Vec ι) :
    restrictBilin S f x y = f (coordProj S x) (coordProj S y) := rfl

/-- Restriction of a bilinear form to `U ⊗ U` for a subspace `U`, in the ambient encoding: we use
mathlib's `LinearMap.BilinForm.restrict`, since a general subspace has no coordinate projection. -/
abbrev restrictBilinSubmodule (U : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) : LinearMap.BilinForm (ZMod 2) U :=
  f.restrict U

/-- Rank of a bilinear form restricted to a subspace. -/
def bilinRankOn (U : Submodule (ZMod 2) (F2Vec ι))
    (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (f.restrict U))

/-- Symmetry of a bilinear form: `f x y = f y x` for all `x, y`. -/
def IsSymm (f : LinearMap.BilinForm (ZMod 2) (F2Vec ι)) : Prop :=
  ∀ x y, f x y = f y x

end

end Hardness.FourToOne
