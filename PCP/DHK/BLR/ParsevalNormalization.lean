import PCP.DHK.BLR.GlobalAcceptanceCharacters

/-!
# Parseval normalization for folded BLR coefficients

This file proves the normalization step of Appendix C of Moshkovitz–Raz (MR) in the analysis of
the folded Blum–Luby–Rubinfeld (BLR) test: the folded coefficient of `f` at a linear candidate
`L` is the additive-character Fourier coefficient of the unit phase `x ↦ ψ(f x)`, so by Parseval
the squared magnitudes of all folded coefficients sum to one
(`sum_normSq_foldedComplexCoeff_eq_one`). For homogeneous words the real coefficients
`(|F| · Pr[f = L] - 1) / (|F| - 1)` therefore have squares summing to one
(`sum_sq_realAgreementCoeff_eq_one`).
-/

namespace PCP.DHK

open scoped BigOperators ComplexConjugate

noncomputable section

namespace HadLintest

namespace BLRCharacters

variable {F : Type*} {m : ℕ} [Field F] [Fintype F]

local notation "ψF" => AddChar.FiniteField.primitiveChar_to_Complex F

/-- The finite-field primitive character has squared norm one at every point. -/
theorem normSq_primitiveChar_eq_one (a : F) :
    Complex.normSq (ψF a) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self]
  rw [← (AddChar.inv_apply_eq_conj (ψ := ψF) a)]
  rw [inv_mul_cancel₀ (AddChar.val_isUnit ψF a).ne_zero]
  norm_num

/--
The Fourier coefficient of the BLR phase `x ↦ ψ(f x)` at the additive character
coming from a global linear map is the folded complex coefficient for that map.
-/
theorem addCharFourierCoeff_blrPhase_one_hadLinearAddChar_eq_foldedComplexCoeff
    (f : HadAmbient F m → F) (L : HadAmbient F m →ₗ[F] F) :
    PCP.addCharFourierCoeff
        (blrPhase (F := F) (m := m) f 1)
        (hadLinearAddChar (F := F) (m := m) L) =
      foldedComplexCoeff (F := F) (m := m) f L := by
  rw [PCP.addCharFourierCoeff_eq_complexAvg_conj_mul]
  unfold foldedComplexCoeff blrPhase hadLinearAddChar
  apply congrArg PCP.complexAvg
  funext x
  rw [AddChar.map_sub_eq_div]
  rw [AddChar.compAddMonoidHom_apply]
  change (starRingEnd ℂ) (ψF (L x)) * ψF (1 * f x) = ψF (f x) / ψF (L x)
  rw [← (AddChar.inv_apply_eq_conj (ψ := ψF) (L x))]
  simp
  ring

/-- Parseval normalization for the complex folded BLR coefficients. -/
theorem sum_normSq_foldedComplexCoeff_eq_one
    [Fintype (HadAmbient F m →ₗ[F] F)]
    (f : HadAmbient F m → F) :
    (∑ L : HadAmbient F m →ₗ[F] F,
        Complex.normSq (foldedComplexCoeff (F := F) (m := m) f L)) = 1 := by
  let phase : HadAmbient F m → ℂ := blrPhase (F := F) (m := m) f 1
  let toChar : (HadAmbient F m →ₗ[F] F) → AddChar (HadAmbient F m) ℂ :=
    hadLinearAddChar (F := F) (m := m)
  have hbij : Function.Bijective toChar :=
    ⟨hadLinearAddChar_injective (F := F) (m := m),
      hadLinearAddChar_surjective (F := F) (m := m)⟩
  have hreindex :
      (∑ L : HadAmbient F m →ₗ[F] F,
          Complex.normSq
            (PCP.addCharFourierCoeff phase (toChar L))) =
        ∑ χ : AddChar (HadAmbient F m) ℂ,
          Complex.normSq (PCP.addCharFourierCoeff phase χ) := by
    exact Fintype.sum_bijective toChar hbij
      (fun L : HadAmbient F m →ₗ[F] F =>
        Complex.normSq (PCP.addCharFourierCoeff phase (toChar L)))
      (fun χ : AddChar (HadAmbient F m) ℂ =>
        Complex.normSq (PCP.addCharFourierCoeff phase χ))
      (fun _ => rfl)
  calc
    (∑ L : HadAmbient F m →ₗ[F] F,
        Complex.normSq (foldedComplexCoeff (F := F) (m := m) f L))
        =
      ∑ L : HadAmbient F m →ₗ[F] F,
        Complex.normSq
          (PCP.addCharFourierCoeff phase (toChar L)) := by
        refine Finset.sum_congr rfl ?_
        intro L _hL
        rw [addCharFourierCoeff_blrPhase_one_hadLinearAddChar_eq_foldedComplexCoeff]
    _ =
      ∑ χ : AddChar (HadAmbient F m) ℂ,
        Complex.normSq (PCP.addCharFourierCoeff phase χ) := hreindex
    _ = Probability.avg (fun x : HadAmbient F m => Complex.normSq (phase x)) := by
      rw [PCP.sum_normSq_addCharFourierCoeff_eq_ustAvg_normSq]
    _ = 1 := by
      calc
        Probability.avg (fun x : HadAmbient F m => Complex.normSq (phase x))
            = Probability.avg (fun _x : HadAmbient F m => (1 : ℝ)) := by
              apply Probability.avg_eq_of_const
              intro x
              simp [phase, blrPhase, normSq_primitiveChar_eq_one]
        _ = 1 := by
              unfold Probability.avg
              simp [Fintype.card_ne_zero]

/-- For a homogeneous word, the real agreement coefficients
`(|F| · Pr[f = L] - 1) / (|F| - 1)` have squares summing to one. -/
theorem sum_sq_realAgreementCoeff_eq_one
    [Fintype (HadAmbient F m →ₗ[F] F)] [DecidableEq F]
    {f : HadAmbient F m → F} (hf : HomogeneousWord f) :
    (∑ L : HadAmbient F m →ₗ[F] F,
        (((Fintype.card F : ℝ) * linearAgreementProb f L - 1) /
          ((Fintype.card F : ℝ) - 1)) ^ (2 : ℕ)) = 1 := by
  calc
    (∑ L : HadAmbient F m →ₗ[F] F,
        (((Fintype.card F : ℝ) * linearAgreementProb f L - 1) /
          ((Fintype.card F : ℝ) - 1)) ^ (2 : ℕ))
        =
      ∑ L : HadAmbient F m →ₗ[F] F,
        Complex.normSq (foldedComplexCoeff (F := F) (m := m) f L) := by
        refine Finset.sum_congr rfl ?_
        intro L _hL
        let c : ℝ :=
          ((Fintype.card F : ℝ) * linearAgreementProb f L - 1) /
            ((Fintype.card F : ℝ) - 1)
        rw [foldedComplexCoeff_eq_realAgreementCoeff (F := F) (m := m) hf L]
        change c ^ (2 : ℕ) = Complex.normSq (c : ℂ)
        rw [Complex.normSq_ofReal]
        ring
    _ = 1 := sum_normSq_foldedComplexCoeff_eq_one (F := F) (m := m) f

end BLRCharacters

end HadLintest

end

end PCP.DHK
