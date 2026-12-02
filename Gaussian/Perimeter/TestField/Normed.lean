import Gaussian.Perimeter.TestField.CcEmbedding
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Normed structure on the `C¹_c` test spaces

The test spaces `C1cScalar n` and `C1cField n` carry the sup norm, obtained by pulling back the
`SeminormedAddCommGroup` and `NormedSpace` structures of `BoundedContinuousFunction` along the
inclusion `toBCF` (via `C_c.toBoundedContinuousFunction`) with `SeminormedAddCommGroup.induced`.
-/

open scoped CompactlySupported BoundedContinuousFunction

namespace Gaussian

noncomputable section

namespace C1cScalar

variable {n : ℕ}

/-- A scalar test function as a bounded continuous function. -/
def toBCF (φ : C1cScalar n) : (Fin n → ℝ) →ᵇ ℝ :=
  (C1cScalar.toCc (n := n) φ).toBoundedContinuousFunction

@[simp] lemma toBCF_apply (φ : C1cScalar n) (x : Fin n → ℝ) : toBCF (n := n) φ x = φ x := rfl

/-- `toBCF` as an additive group homomorphism. -/
def toBCFAddHom (n : ℕ) : C1cScalar n →+ (Fin n → ℝ) →ᵇ ℝ where
  toFun := toBCF (n := n)
  map_zero' := by
    ext x
    simp [toBCF, C1cScalar.toCc]
  map_add' φ ψ := by
    ext x
    simp [toBCF, C1cScalar.toCc]

/-- `toBCF` as an `ℝ`-linear map; the `NormedSpace` structure on `C1cScalar n` is induced along
it. -/
def toBCFLinear (n : ℕ) : C1cScalar n →ₗ[ℝ] (Fin n → ℝ) →ᵇ ℝ where
  toFun := toBCF (n := n)
  map_add' φ ψ := by
    ext x
    simp [toBCF, C1cScalar.toCc]
  map_smul' c φ := by
    ext x
    simp [toBCF, C1cScalar.toCc, smul_eq_mul]

theorem toBCF_injective : Function.Injective (toBCF (n := n)) := by
  intro φ ψ h
  ext x
  have : toBCF (n := n) φ x = toBCF (n := n) ψ x := by
    simp [h]
  simpa using this

noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (C1cScalar n) :=
  SeminormedAddCommGroup.induced _ _ (toBCFAddHom n)

noncomputable instance instNormedSpace : NormedSpace ℝ (C1cScalar n) :=
  NormedSpace.induced ℝ (C1cScalar n) ((Fin n → ℝ) →ᵇ ℝ) (toBCFLinear n)

@[simp] theorem norm_toBCF_eq_norm (φ : C1cScalar n) : ‖toBCF (n := n) φ‖ = ‖φ‖ := rfl

theorem norm_eq_supAbs (φ : C1cScalar n) : ‖φ‖ = C1cScalar.supAbs (n := n) φ := by
  classical
  -- `‖φ‖` is induced by the inclusion into `BoundedContinuousFunction`, whose norm is a supremum.
  have :
      ‖toBCF (n := n) φ‖ = sSup (Set.range fun x : Fin n → ℝ => |φ x|) := by
    -- Use `‖f‖ = ⨆ x, ‖f x‖` and `sSup_range`.
    simp [toBCF, BoundedContinuousFunction.norm_eq_iSup_norm, C1cScalar.toCc,
      sSup_range, Real.norm_eq_abs]
  simpa [C1cScalar.supAbs, norm_toBCF_eq_norm] using this

end C1cScalar

namespace C1cField

variable {n : ℕ}

/-- A test vector field as a bounded continuous map into `ℝⁿ` (with the sup norm). -/
def toBCF (F : C1cField n) : (Fin n → ℝ) →ᵇ (Fin n → ℝ) :=
  (C1cField.toCc (n := n) F).toBoundedContinuousFunction

@[simp] lemma toBCF_apply (F : C1cField n) (x : Fin n → ℝ) : toBCF (n := n) F x = F x := rfl

/-- `toBCF` as an `ℝ`-linear map; the `NormedSpace` structure on `C1cField n` is induced along
it. -/
def toBCFLinear (n : ℕ) : C1cField n →ₗ[ℝ] (Fin n → ℝ) →ᵇ (Fin n → ℝ) where
  toFun := toBCF (n := n)
  map_add' F G := by
    ext x i
    simp [toBCF, C1cField.toCc]
  map_smul' c F := by
    ext x i
    simp [toBCF, C1cField.toCc, smul_eq_mul]

theorem toBCF_injective : Function.Injective (toBCF (n := n)) := by
  intro F G h
  ext x i
  have : toBCF (n := n) F x i = toBCF (n := n) G x i := by
    simp [h]
  simpa using this

noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (C1cField n) :=
  SeminormedAddCommGroup.induced _ _ (toBCFLinear n).toAddMonoidHom

noncomputable instance instNormedSpace : NormedSpace ℝ (C1cField n) :=
  NormedSpace.induced ℝ (C1cField n) ((Fin n → ℝ) →ᵇ (Fin n → ℝ)) (toBCFLinear n)

@[simp] theorem norm_toBCF_eq_norm (F : C1cField n) : ‖toBCF (n := n) F‖ = ‖F‖ := rfl

end C1cField

end

end Gaussian
