import Grassmann.Affine.Flat.Basic

/-!
# Exact affine BLR algebra

The exact (zero-error) algebraic part of the affine Blum–Luby–Rubinfeld (BLR) test. A function
`f : V → K` satisfying the parallelogram identity `f x + f (x + a + b) = f (x + a) + f (x + b)`
has an additive normalized part `x ↦ f x - f 0`; if that normalized part also commutes with
scalars, it is a linear map, so `f` is affine (`exists_linear_add_const_of_exact_affine_blr`).
Conversely every affine function passes both checks.
-/

namespace Grassmann.Affine

noncomputable section

namespace AffineBLR

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The normalized function `x ↦ f x - f 0`. -/
def normalized (f : V → K) (x : V) : K :=
  f x - f 0

/-- The parallelogram identity `f x + f (x + a + b) = f (x + a) + f (x + b)` for all `x a b`. -/
def ParallelogramIdentity (f : V → K) : Prop :=
  ∀ x a b : V, f x + f (x + a + b) = f (x + a) + f (x + b)

/-- The normalized function commutes with scalars: `f (c • x) - f 0 = c * (f x - f 0)`. -/
def NormalizedScalarLinear (f : V → K) : Prop :=
  ∀ c : K, ∀ x : V, normalized f (c • x) = c * normalized f x

omit [Module K V] in
/--
The parallelogram identity implies additivity of the normalized function
`x ↦ f x - f 0`.
-/
theorem normalized_add_of_parallelogram
    {f : V → K} (hpar : ParallelogramIdentity f) (x y : V) :
    normalized f (x + y) = normalized f x + normalized f y := by
  unfold ParallelogramIdentity at hpar
  unfold normalized
  have h := hpar 0 x y
  simp at h
  linear_combination h

/--
The normalized function `x ↦ f x - f 0` as a `K`-linear map, for `f` satisfying the parallelogram
identity and scalar-linearity.
-/
def linearPartOfExactBLR
    (f : V → K) (hpar : ParallelogramIdentity f)
    (hsmul : NormalizedScalarLinear f) : V →ₗ[K] K where
  toFun := normalized f
  map_add' x y := normalized_add_of_parallelogram hpar x y
  map_smul' c x := hsmul c x

/-- `f x = L x + f 0`, where `L` is the linear map `linearPartOfExactBLR`. -/
theorem eq_linearPart_add_const
    (f : V → K) (hpar : ParallelogramIdentity f)
    (hsmul : NormalizedScalarLinear f) (x : V) :
    f x = linearPartOfExactBLR f hpar hsmul x + f 0 := by
  change f x = normalized f x + f 0
  unfold normalized
  ring_nf

/--
Exact affine BLR: a function satisfying the parallelogram identity everywhere and whose normalized
part commutes with scalars is affine, `f x = L x + c` for a linear `L` and a constant `c`.
-/
theorem exists_linear_add_const_of_exact_affine_blr
    (f : V → K) (hpar : ParallelogramIdentity f)
    (hsmul : NormalizedScalarLinear f) :
    ∃ L : V →ₗ[K] K, ∃ c : K, ∀ x : V, f x = L x + c := by
  refine ⟨linearPartOfExactBLR f hpar hsmul, f 0, ?_⟩
  exact eq_linearPart_add_const f hpar hsmul

/-- Any explicitly affine function satisfies the parallelogram identity. -/
theorem parallelogramIdentity_linear_add_const
    (L : V →ₗ[K] K) (c : K) :
    ParallelogramIdentity (fun x : V => L x + c) := by
  intro x a b
  simp [map_add]
  ring

/-- Any explicitly affine function has scalar-linear normalized part. -/
theorem normalizedScalarLinear_linear_add_const
    (L : V →ₗ[K] K) (c : K) :
    NormalizedScalarLinear (fun x : V => L x + c) := by
  intro r x
  unfold normalized
  simp [map_smul]

end AffineBLR

end

end Grassmann.Affine
