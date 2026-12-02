import PCP.DHK.BLR.GlobalAcceptanceCharacters

/-!
# Homogeneous BLR cubic collapse

This file proves the elementary nonzero-character collapse used in
Moshkovitz–Raz (MR) Appendix C. For a homogeneous folded word, the Fourier coefficients of
the nonzero BLR (Blum–Luby–Rubinfeld) phase `x ↦ ψ(a f x)` are the folded coefficients,
after reindexing linear functionals by scalar multiplication.
-/

namespace PCP.DHK

open scoped BigOperators ComplexConjugate

noncomputable section

namespace HadLintest

namespace BLRCharacters

variable {F : Type*} {m : ℕ} [Field F] [Fintype F]

local notation "cavg" => PCP.complexAvg

local instance : Fintype (HadAmbient F m →ₗ[F] F) :=
  Fintype.ofEquiv (HadAmbient F m) (hadAmbientDualEquiv F m).toEquiv

/--
For a homogeneous folded word and a nonzero field multiplier `a`, the Fourier
coefficient of the BLR phase at the character attached to `a • L` is the
folded coefficient attached to `L`.
-/
theorem addCharFourierCoeff_blrPhase_hadLinearAddChar_smul
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    {a : F} (ha : a ≠ 0) (L : HadAmbient F m →ₗ[F] F) :
    PCP.addCharFourierCoeff
        (blrPhase (F := F) (m := m) f a)
        (hadLinearAddChar (F := F) (m := m) (a • L)) =
      foldedComplexCoeff (F := F) (m := m) f L := by
  rw [PCP.addCharFourierCoeff_eq_complexAvg_conj_mul]
  rw [← foldedComplexCoeff_nonzero_character_eq (F := F) (m := m) hf L ha]
  apply congrArg cavg
  funext x
  unfold blrPhase hadLinearAddChar
  calc
    conj (((AddChar.FiniteField.primitiveChar_to_Complex F).compAddMonoidHom
        (a • L).toAddMonoidHom) x) *
        AddChar.FiniteField.primitiveChar_to_Complex F (a * f x)
        =
      (AddChar.FiniteField.primitiveChar_to_Complex F ((a • L) x))⁻¹ *
        AddChar.FiniteField.primitiveChar_to_Complex F (a * f x) := by
        change
          conj (AddChar.FiniteField.primitiveChar_to_Complex F ((a • L) x)) *
              AddChar.FiniteField.primitiveChar_to_Complex F (a * f x) =
            (AddChar.FiniteField.primitiveChar_to_Complex F ((a • L) x))⁻¹ *
              AddChar.FiniteField.primitiveChar_to_Complex F (a * f x)
        rw [show conj (AddChar.FiniteField.primitiveChar_to_Complex F ((a • L) x)) =
            (AddChar.FiniteField.primitiveChar_to_Complex F ((a • L) x))⁻¹ by
          rw [(AddChar.inv_apply_eq_conj
            (ψ := AddChar.FiniteField.primitiveChar_to_Complex F) ((a • L) x)).symm]]
    _ =
      AddChar.FiniteField.primitiveChar_to_Complex F (a * f x) /
        AddChar.FiniteField.primitiveChar_to_Complex F ((a • L) x) := by
        ring
    _ =
      AddChar.FiniteField.primitiveChar_to_Complex F (a * f x - (a • L) x) := by
        rw [AddChar.map_sub_eq_div]
    _ =
      AddChar.FiniteField.primitiveChar_to_Complex F (a * (f x - L x)) := by
        congr 1
        simp [sub_eq_add_neg, mul_add]

/-- Scalar multiplication by a nonzero field element permutes linear functionals. -/
def linearMapSmulNonzeroEquiv (a : F) (ha : a ≠ 0) :
    (HadAmbient F m →ₗ[F] F) ≃ (HadAmbient F m →ₗ[F] F) where
  toFun L := a • L
  invFun L := a⁻¹ • L
  left_inv L := by
    ext x
    simp [ha]
  right_inv L := by
    ext x
    simp [ha]

/-- Finite sums over linear functionals may be reindexed by nonzero scalar multiplication. -/
theorem sum_linearMap_smul_nonzero
    (a : F) (ha : a ≠ 0) (g : (HadAmbient F m →ₗ[F] F) → ℂ) :
    (∑ L : HadAmbient F m →ₗ[F] F, g (a • L)) =
      ∑ L : HadAmbient F m →ₗ[F] F, g L := by
  exact (Fintype.sum_equiv
    (linearMapSmulNonzeroEquiv (F := F) (m := m) a ha)
    (fun L : HadAmbient F m →ₗ[F] F => g ((linearMapSmulNonzeroEquiv
      (F := F) (m := m) a ha) L))
    g
    (fun _ => rfl))

/--
The cubic Fourier sum for a nonzero BLR phase collapses to the diagonal cubic
sum of folded homogeneous coefficients, indexed by linear functionals.
-/
theorem blrPhase_nonzero_fourierCoeff_cubic_eq_foldedComplexCoeff
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    {a : F} (ha : a ≠ 0) :
    (∑ χ : AddChar (HadAmbient F m) ℂ,
        PCP.addCharFourierCoeff
            (blrPhase (F := F) (m := m) f a) χ *
          PCP.addCharFourierCoeff
            (blrPhase (F := F) (m := m) f a) χ *
            conj (PCP.addCharFourierCoeff
              (blrPhase (F := F) (m := m) f a) χ)) =
      ∑ L : HadAmbient F m →ₗ[F] F,
        foldedComplexCoeff (F := F) (m := m) f L *
          foldedComplexCoeff (F := F) (m := m) f L *
          conj (foldedComplexCoeff (F := F) (m := m) f L) := by
  classical
  let term : AddChar (HadAmbient F m) ℂ → ℂ := fun χ =>
    PCP.addCharFourierCoeff
        (blrPhase (F := F) (m := m) f a) χ *
      PCP.addCharFourierCoeff
        (blrPhase (F := F) (m := m) f a) χ *
        conj (PCP.addCharFourierCoeff
          (blrPhase (F := F) (m := m) f a) χ)
  calc
    (∑ χ : AddChar (HadAmbient F m) ℂ, term χ)
        =
      ∑ L : HadAmbient F m →ₗ[F] F,
        term (hadLinearAddChar (F := F) (m := m) L) := by
        exact (Fintype.sum_equiv
          (Equiv.ofBijective
            (hadLinearAddChar (F := F) (m := m))
            ⟨hadLinearAddChar_injective (F := F) (m := m),
              hadLinearAddChar_surjective (F := F) (m := m)⟩)
          (fun L : HadAmbient F m →ₗ[F] F =>
            term ((Equiv.ofBijective
              (hadLinearAddChar (F := F) (m := m))
              ⟨hadLinearAddChar_injective (F := F) (m := m),
                hadLinearAddChar_surjective (F := F) (m := m)⟩) L))
          term
          (fun _ => rfl)).symm
    _ =
      ∑ L : HadAmbient F m →ₗ[F] F,
        term (hadLinearAddChar (F := F) (m := m) (a • L)) := by
        rw [sum_linearMap_smul_nonzero (F := F) (m := m) a ha
          (fun L : HadAmbient F m →ₗ[F] F =>
            term (hadLinearAddChar (F := F) (m := m) L))]
    _ =
      ∑ L : HadAmbient F m →ₗ[F] F,
        foldedComplexCoeff (F := F) (m := m) f L *
          foldedComplexCoeff (F := F) (m := m) f L *
          conj (foldedComplexCoeff (F := F) (m := m) f L) := by
        apply Finset.sum_congr rfl
        intro L _hL
        simp [term, addCharFourierCoeff_blrPhase_hadLinearAddChar_smul
          (F := F) (m := m) hf ha L]

/--
The nonzero BLR defect character term is the folded-coefficient cubic sum.
-/
theorem globalBLRCharacterTerm_nonzero_eq_foldedComplexCoeff_cubic
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    {a : F} (ha : a ≠ 0) :
    cavg (fun xy : HadAmbient F m × HadAmbient F m =>
        AddChar.FiniteField.primitiveChar_to_Complex F
          (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2)))) =
      ∑ L : HadAmbient F m →ₗ[F] F,
        foldedComplexCoeff (F := F) (m := m) f L *
          foldedComplexCoeff (F := F) (m := m) f L *
          conj (foldedComplexCoeff (F := F) (m := m) f L) := by
  rw [globalBLRCharacterTerm_eq_fourierCoeff_cubic (F := F) (m := m) f a]
  exact blrPhase_nonzero_fourierCoeff_cubic_eq_foldedComplexCoeff
    (F := F) (m := m) hf ha

/--
Replacing folded complex coefficients by their real agreement-coefficient
formula gives the MR Appendix C real cubic sum for each nonzero character.
-/
theorem globalBLRCharacterTerm_nonzero_eq_realAgreementCoeff_cubic
    [DecidableEq F]
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    {a : F} (ha : a ≠ 0) :
    cavg (fun xy : HadAmbient F m × HadAmbient F m =>
        AddChar.FiniteField.primitiveChar_to_Complex F
          (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2)))) =
      ∑ L : HadAmbient F m →ₗ[F] F,
        ((((Fintype.card F : ℝ) * linearAgreementProb f L - 1) /
            ((Fintype.card F : ℝ) - 1) : ℝ) : ℂ) ^
          (3 : ℕ) := by
  rw [globalBLRCharacterTerm_nonzero_eq_foldedComplexCoeff_cubic (F := F) (m := m) hf ha]
  apply Finset.sum_congr rfl
  intro L _hL
  rw [foldedComplexCoeff_eq_realAgreementCoeff (F := F) (m := m) hf L]
  norm_num [pow_succ, Complex.conj_ofReal]

end BLRCharacters

end HadLintest

end

end PCP.DHK
