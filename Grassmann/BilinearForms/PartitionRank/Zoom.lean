import Grassmann.BilinearForms.PartitionRank.RankTwoBias

/-!
# Partition subspaces and affine partition zooms

A partition constraint on the tensor space `F₂^{p×r×q}` is a map `γ ⊗ id`, where `γ` is a
linear map out of the factors on one side of a proper cut of the three coordinates (six
choices: `U`, `V`, `W`, `UV`, `UW`, `VW`). A partition subspace is the common kernel of finitely
many such constraints, its complexity is the sum of the target dimensions of the `γ`s, and a
partition zoom is an affine translate of a partition subspace. The last results show that the
density of `x0 + H` inside `x0 + K` is `2^{-dim π(K)}`, where `π` is the quotient map modulo
`H`, and hence at least `2^{-R}` when `dim π(K) ≤ R`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The partition contraction for the cut `U | VW`. -/
def tensorPartitionContractionU {p r q d : ℕ}
    (gamma : (Fin p → F2) →ₗ[F2] (Fin d → F2)) :
    TensorSpace p r q →ₗ[F2] (Fin d → Fin r → Fin q → F2) where
  toFun T e j k := gamma (fun i => T i j k) e
  map_add' T S := by
    ext e j k
    exact congrFun
      (gamma.map_add (fun i => T i j k) (fun i => S i j k)) e
  map_smul' s T := by
    ext e j k
    exact congrFun (gamma.map_smul s (fun i => T i j k)) e

/-- The partition contraction for the cut `V | UW`. -/
def tensorPartitionContractionV {p r q d : ℕ}
    (gamma : (Fin r → F2) →ₗ[F2] (Fin d → F2)) :
    TensorSpace p r q →ₗ[F2] (Fin d → Fin p → Fin q → F2) where
  toFun T e i k := gamma (fun j => T i j k) e
  map_add' T S := by
    ext e i k
    exact congrFun
      (gamma.map_add (fun j => T i j k) (fun j => S i j k)) e
  map_smul' s T := by
    ext e i k
    exact congrFun (gamma.map_smul s (fun j => T i j k)) e

/-- The partition contraction for the cut `W | UV`. -/
def tensorPartitionContractionW {p r q d : ℕ}
    (gamma : (Fin q → F2) →ₗ[F2] (Fin d → F2)) :
    TensorSpace p r q →ₗ[F2] (Fin d → Fin p → Fin r → F2) where
  toFun T e i j := gamma (fun k => T i j k) e
  map_add' T S := by
    ext e i j
    exact congrFun
      (gamma.map_add (fun k => T i j k) (fun k => S i j k)) e
  map_smul' s T := by
    ext e i j
    exact congrFun (gamma.map_smul s (fun k => T i j k)) e

/-- The partition contraction for the cut `UV | W`. -/
def tensorPartitionContractionUV {p r q d : ℕ}
    (gamma : MatrixSpace p r →ₗ[F2] (Fin d → F2)) :
    TensorSpace p r q →ₗ[F2] (Fin d → Fin q → F2) where
  toFun T e k := gamma (fun i j => T i j k) e
  map_add' T S := by
    ext e k
    exact congrFun
      (gamma.map_add (fun i j => T i j k) (fun i j => S i j k)) e
  map_smul' s T := by
    ext e k
    exact congrFun (gamma.map_smul s (fun i j => T i j k)) e

/-- The partition contraction for the cut `UW | V`. -/
def tensorPartitionContractionUW {p r q d : ℕ}
    (gamma : MatrixSpace p q →ₗ[F2] (Fin d → F2)) :
    TensorSpace p r q →ₗ[F2] (Fin d → Fin r → F2) where
  toFun T e j := gamma (fun i k => T i j k) e
  map_add' T S := by
    ext e j
    exact congrFun
      (gamma.map_add (fun i k => T i j k) (fun i k => S i j k)) e
  map_smul' s T := by
    ext e j
    exact congrFun (gamma.map_smul s (fun i k => T i j k)) e

/-- The partition contraction for the cut `VW | U`. -/
def tensorPartitionContractionVW {p r q d : ℕ}
    (gamma : MatrixSpace r q →ₗ[F2] (Fin d → F2)) :
    TensorSpace p r q →ₗ[F2] (Fin d → Fin p → F2) where
  toFun T e i := gamma (fun j k => T i j k) e
  map_add' T S := by
    ext e i
    exact congrFun
      (gamma.map_add (fun j k => T i j k) (fun j k => S i j k)) e
  map_smul' s T := by
    ext e i
    exact congrFun (gamma.map_smul s (fun j k => T i j k)) e

/-- One proper-cut constraint `γ ⊗ id` used to define a partition subspace. The natural
number `d` is the dimension of the target `Fin d → F2` of `γ`. -/
inductive TensorPartitionConstraint (p r q : ℕ)
  | u (d : ℕ) (gamma : (Fin p → F2) →ₗ[F2] (Fin d → F2))
  | v (d : ℕ) (gamma : (Fin r → F2) →ₗ[F2] (Fin d → F2))
  | w (d : ℕ) (gamma : (Fin q → F2) →ₗ[F2] (Fin d → F2))
  | uv (d : ℕ) (gamma : MatrixSpace p r →ₗ[F2] (Fin d → F2))
  | uw (d : ℕ) (gamma : MatrixSpace p q →ₗ[F2] (Fin d → F2))
  | vw (d : ℕ) (gamma : MatrixSpace r q →ₗ[F2] (Fin d → F2))

namespace TensorPartitionConstraint

/-- The contribution of one proper-cut constraint to partition complexity. -/
def complexity {p r q : ℕ} : TensorPartitionConstraint p r q → ℕ
  | .u d _ | .v d _ | .w d _ | .uv d _ | .uw d _ | .vw d _ => d

/-- The kernel of the map `γ ⊗ id` represented by a proper-cut constraint. -/
def kernel {p r q : ℕ} :
    TensorPartitionConstraint p r q → Submodule F2 (TensorSpace p r q)
  | .u _ gamma => LinearMap.ker (tensorPartitionContractionU gamma)
  | .v _ gamma => LinearMap.ker (tensorPartitionContractionV gamma)
  | .w _ gamma => LinearMap.ker (tensorPartitionContractionW gamma)
  | .uv _ gamma => LinearMap.ker (tensorPartitionContractionUV gamma)
  | .uw _ gamma => LinearMap.ker (tensorPartitionContractionUW gamma)
  | .vw _ gamma => LinearMap.ker (tensorPartitionContractionVW gamma)

end TensorPartitionConstraint

/-- The common kernel of a list of proper-cut contractions. -/
def tensorPartitionSubspace {p r q : ℕ} :
    List (TensorPartitionConstraint p r q) →
      Submodule F2 (TensorSpace p r q)
  | [] => ⊤
  | C :: constraints => C.kernel ⊓ tensorPartitionSubspace constraints

/-- The complexity of a list of proper-cut constraints: the sum of their target dimensions `d`. -/
def tensorPartitionComplexity {p r q : ℕ}
    (constraints : List (TensorPartitionConstraint p r q)) : ℕ :=
  (constraints.map TensorPartitionConstraint.complexity).sum

@[simp] theorem tensorPartitionSubspace_nil {p r q : ℕ} :
    tensorPartitionSubspace ([] : List (TensorPartitionConstraint p r q)) = ⊤ := by
  rfl

@[simp] theorem tensorPartitionSubspace_cons {p r q : ℕ}
    (C : TensorPartitionConstraint p r q)
    (constraints : List (TensorPartitionConstraint p r q)) :
    tensorPartitionSubspace (C :: constraints) =
      C.kernel ⊓ tensorPartitionSubspace constraints := by
  rfl

/-- An affine partition zoom: the translate `center + V` of the partition subspace `V` cut out
by a list of proper-cut constraints. -/
structure TensorPartitionZoom (p r q : ℕ) where
  center : TensorSpace p r q
  constraints : List (TensorPartitionConstraint p r q)

namespace TensorPartitionZoom

/-- The direction subspace underlying an affine partition zoom. -/
def direction {p r q : ℕ} (Z : TensorPartitionZoom p r q) :
    Submodule F2 (TensorSpace p r q) :=
  tensorPartitionSubspace Z.constraints

/-- Membership in the affine translate of the common kernel. -/
def Holds {p r q : ℕ} (Z : TensorPartitionZoom p r q)
    (T : TensorSpace p r q) : Prop :=
  T - Z.center ∈ Z.direction

instance {p r q : ℕ} (Z : TensorPartitionZoom p r q)
    (T : TensorSpace p r q) : Decidable (Z.Holds T) :=
  Classical.propDecidable _

/-- The points of a partition zoom, as a subtype of the tensor space. -/
abbrev Carrier {p r q : ℕ} (Z : TensorPartitionZoom p r q) :=
  {T : TensorSpace p r q // Z.Holds T}

/-- The complexity of an affine partition zoom: the complexity of its list of constraints. -/
def complexity {p r q : ℕ} (Z : TensorPartitionZoom p r q) : ℕ :=
  tensorPartitionComplexity Z.constraints

@[simp] theorem holds_center {p r q : ℕ} (Z : TensorPartitionZoom p r q) :
    Z.Holds Z.center := by
  simp [Holds, direction]

end TensorPartitionZoom

/-- The quotient map modulo `H`, restricted to a subspace `K`. -/
def partitionQuotientRestriction {p r q : ℕ}
    (H K : Submodule F2 (TensorSpace p r q)) :
    K →ₗ[F2] (TensorSpace p r q ⧸ H) :=
  H.mkQ.comp K.subtype

@[simp] theorem partitionQuotientRestriction_apply {p r q : ℕ}
    (H K : Submodule F2 (TensorSpace p r q)) (x : K) :
    partitionQuotientRestriction H K x = Submodule.Quotient.mk x.1 := by
  rfl

/-- The fraction of `k ∈ K` lying in `H`. This is the density of the affine coset `x0 + H`
inside `x0 + K` for any common center `x0`. -/
noncomputable def affineCosetDensityOnSubspace {p r q : ℕ}
    (H K : Submodule F2 (TensorSpace p r q)) : ℝ := by
  classical
  exact Probability.avg (fun x : K => if x.1 ∈ H then (1 : ℝ) else 0)

/-- The density of `x0 + H` inside `x0 + K` is `2^{-dim π(K)}`, the reciprocal of the size of
the image of `K` in the quotient modulo `H`. -/
theorem affineCosetDensityOnSubspace_eq_invPow_quotientImage {p r q : ℕ}
    (H K : Submodule F2 (TensorSpace p r q)) :
    affineCosetDensityOnSubspace H K =
      ((2 : ℝ) ^ Module.finrank F2
        (LinearMap.range (partitionQuotientRestriction H K)))⁻¹ := by
  classical
  rw [affineCosetDensityOnSubspace]
  rw [show (fun x : K => if x.1 ∈ H then (1 : ℝ) else 0) =
      fun x : K =>
        if partitionQuotientRestriction H K x = 0 then (1 : ℝ) else 0 by
    funext x
    rw [partitionQuotientRestriction_apply,
      Submodule.Quotient.mk_eq_zero]]
  exact avg_linearMap_kernel_indicator_eq_invPow _

/-- A quotient image of dimension at most `R` gives affine-coset density at
least `2^(-R)` inside the partition direction. -/
theorem invPow_le_affineCosetDensityOnSubspace_of_quotientImage_finrank_le
    {p r q R : ℕ} (H K : Submodule F2 (TensorSpace p r q))
    (hdim : Module.finrank F2
      (LinearMap.range (partitionQuotientRestriction H K)) ≤ R) :
    ((2 : ℝ) ^ R)⁻¹ ≤ affineCosetDensityOnSubspace H K := by
  rw [affineCosetDensityOnSubspace_eq_invPow_quotientImage]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hdim

/-- `invPow_le_affineCosetDensityOnSubspace_of_quotientImage_finrank_le` for the direction
subspace of an affine partition zoom. -/
theorem TensorPartitionZoom.invPow_le_cosetDensity_of_quotientImage_finrank_le
    {p r q R : ℕ} (Z : TensorPartitionZoom p r q)
    (H : Submodule F2 (TensorSpace p r q))
    (hdim : Module.finrank F2
      (LinearMap.range (partitionQuotientRestriction H Z.direction)) ≤ R) :
    ((2 : ℝ) ^ R)⁻¹ ≤ affineCosetDensityOnSubspace H Z.direction := by
  exact invPow_le_affineCosetDensityOnSubspace_of_quotientImage_finrank_le
    H Z.direction hdim

end
end Grassmann.BilinearForms
