import PCP.DHK.BLR.FoldedInverse
import PCP.DHK.SubspaceAgreement.LinearFunctionalCount
import PCP.MRLowDegree.Section5.CharacterFrequency
import PCP.LDT.Fourier.Variance

/-!
# Finite-field characters for the folded BLR theorem

For the finite-field Blum–Luby–Rubinfeld (BLR) theorem of Appendix C of Moshkovitz–Raz (MR),
used by Dinur–Harsha–Kindler (DHK), this file identifies the linear functionals on `F^m` (the
global linear Hadamard candidates) with the additive characters of `F^m`
(`hadLinearAddChar`, a bijection), and proves the change of variables `u = a x` by which all
nonzero field characters give the same folded correlation coefficient `foldedComplexCoeff f L`
for a homogeneous word (`foldedComplexCoeff_nonzero_character_eq`). The plane-local lower
bound `Lin(f|plane)^3 ≤ BLR(f|plane)` is proved separately, by counting, in
`PCP.DHK.BLR.Plane.FinalLower`.
-/

namespace PCP.DHK

open scoped BigOperators ComplexConjugate

noncomputable section

namespace HadLintest

namespace BLRCharacters

variable {F : Type*} {m : ℕ} [Field F] [Fintype F]

local notation "ψF" => AddChar.FiniteField.primitiveChar_to_Complex F
local notation "cavg" => PCP.complexAvg

/-- Additive character on `F^m` associated to a global linear functional. -/
def hadLinearAddChar (L : HadAmbient F m →ₗ[F] F) :
    AddChar (HadAmbient F m) ℂ :=
  (AddChar.FiniteField.primitiveChar_to_Complex F).compAddMonoidHom L.toAddMonoidHom

/--
The character attached to the linear functional with coefficient vector `ξ` is the frequency
character of `ξ` used in the finite Fourier basis of the low-degree-test sampler.
-/
theorem hadLinearAddChar_hadAmbientDualEquiv
    (ξ : HadAmbient F m) :
    hadLinearAddChar (F := F) ((hadAmbientDualEquiv F m) ξ) =
      PCP.MRLowDegree.finiteFieldLinearAddChar (F := F) ξ := by
  ext x
  simp [hadLinearAddChar, PCP.MRLowDegree.finiteFieldLinearAddChar,
    PCP.MRLowDegree.finiteFieldDotAddMonoidHom,
    hadAmbientDualEquiv_apply_apply, mul_comm]

/-- The map from linear functionals to additive characters is injective. -/
theorem hadLinearAddChar_injective :
    Function.Injective (hadLinearAddChar (F := F) (m := m)) := by
  intro L M hLM
  let ξ : HadAmbient F m := (hadAmbientDualEquiv F m).symm L
  let η : HadAmbient F m := (hadAmbientDualEquiv F m).symm M
  have hξ :
      PCP.MRLowDegree.finiteFieldLinearAddChar (F := F) ξ =
        PCP.MRLowDegree.finiteFieldLinearAddChar (F := F) η := by
    rw [← hadLinearAddChar_hadAmbientDualEquiv (F := F) (m := m) ξ,
      ← hadLinearAddChar_hadAmbientDualEquiv (F := F) (m := m) η]
    simp [ξ, η, hLM]
  have hξη : ξ = η :=
    PCP.MRLowDegree.finiteFieldLinearAddChar_injective (F := F) hξ
  calc
    L = (hadAmbientDualEquiv F m) ξ := by simp [ξ]
    _ = (hadAmbientDualEquiv F m) η := by rw [hξη]
    _ = M := by simp [η]

/-- The zero linear functional gives the trivial additive character. -/
@[simp]
theorem hadLinearAddChar_zero :
    hadLinearAddChar (F := F) (m := m) 0 = 0 := by
  ext x
  simp [hadLinearAddChar]

/-- A Hadamard linear functional gives the trivial character iff it is zero. -/
theorem hadLinearAddChar_eq_zero_iff
    (L : HadAmbient F m →ₗ[F] F) :
    hadLinearAddChar (F := F) (m := m) L = 0 ↔ L = 0 := by
  constructor
  · intro h
    exact hadLinearAddChar_injective (F := F) (m := m) (by simpa using h)
  · intro h
    rw [h, hadLinearAddChar_zero]

/-- Every additive character on `F^m` comes from a global linear functional. -/
theorem hadLinearAddChar_surjective :
    Function.Surjective (hadLinearAddChar (F := F) (m := m)) := by
  intro χ
  rcases PCP.MRLowDegree.finiteFieldLinearAddChar_surjective
      (F := F) (m := m) χ with ⟨ξ, hξ⟩
  refine ⟨(hadAmbientDualEquiv F m) ξ, ?_⟩
  rw [hadLinearAddChar_hadAmbientDualEquiv]
  exact hξ

/-- The average of a linear additive character is `1` for `L = 0` and `0` otherwise. -/
theorem complexAvg_hadLinearAddChar_eq_ite
    [DecidableEq (HadAmbient F m →ₗ[F] F)]
    (L : HadAmbient F m →ₗ[F] F) :
    cavg (fun x : HadAmbient F m => hadLinearAddChar (F := F) (m := m) L x) =
      if L = 0 then 1 else 0 := by
  classical
  rw [PCP.complexAvg.addChar_eq_ite]
  by_cases hL : L = 0
  · simp [hL]
  · have hchar : hadLinearAddChar (F := F) (m := m) L ≠ 0 := by
      exact mt (hadLinearAddChar_eq_zero_iff (F := F) (m := m) L).1 hL
    simp [hL, hchar]

/-- Scalar multiplication by a nonzero field element is a permutation of `F^m`. -/
def smulNonzeroEquiv (a : F) (ha : a ≠ 0) :
    HadAmbient F m ≃ HadAmbient F m where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := by
    ext i
    simp [Pi.smul_apply, ha]
  right_inv x := by
    ext i
    simp [Pi.smul_apply, ha]

/-- Uniform complex averages are invariant under reindexing by an equivalence. -/
theorem complexAvg_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (f : Ω' → ℂ) :
    cavg f = cavg (fun ω : Ω => f (e ω)) := by
  unfold PCP.complexAvg
  have hcard : Fintype.card Ω = Fintype.card Ω' := Fintype.card_congr e
  have hsum :
      (∑ x : Ω', f x) = ∑ x : Ω, f (e x) := by
    exact (Fintype.sum_equiv e (fun x : Ω => f (e x)) f (fun _ => rfl)).symm
  rw [hsum, hcard]

/-- Uniform complex averages are invariant under nonzero scalar dilation. -/
theorem complexAvg_smul_nonzero
    (a : F) (ha : a ≠ 0) (g : HadAmbient F m → ℂ) :
    cavg g = cavg (fun x : HadAmbient F m => g (a • x)) := by
  exact complexAvg_equiv (smulNonzeroEquiv (F := F) (m := m) a ha) g

/-- The complex folded correlation coefficient of `f` with the linear candidate `L`: the
average of `ψ(f x - L x)` over `x ∈ F^m`, for the primitive additive character `ψ` of `F`. -/
def foldedComplexCoeff
    (f : HadAmbient F m → F) (L : HadAmbient F m →ₗ[F] F) : ℂ :=
  cavg (fun x : HadAmbient F m => ψF (f x - L x))

/--
For a homogeneous folded word, the correlation with every nonzero field character `a`,
the average of `ψ(a (f x - L x))`, equals the folded coefficient `foldedComplexCoeff f L`. This is
the step of MR Appendix C in which the nonzero additive characters collapse to the same `c_L`,
by the change of variables `u = a x`.
-/
theorem foldedComplexCoeff_nonzero_character_eq
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    (L : HadAmbient F m →ₗ[F] F) {a : F} (ha : a ≠ 0) :
    cavg (fun x : HadAmbient F m => ψF (a * (f x - L x))) =
      foldedComplexCoeff (F := F) (m := m) f L := by
  unfold foldedComplexCoeff
  rw [complexAvg_smul_nonzero (F := F) (m := m) a ha
    (fun u : HadAmbient F m => ψF (f u - L u))]
  apply congrArg cavg
  funext x
  have harg : f (a • x) - L (a • x) = a * (f x - L x) := by
    rw [hf a x, map_smul]
    simp [smul_eq_mul]
    ring
  rw [harg]

end BLRCharacters

end HadLintest

end

end PCP.DHK
