import PCP.DHK.BLR.FoldedGlobalUpper

/-!
# The BLR linearity test over `ZMod 2`

This file proves the Fourier-analytic bound for the Blum–Luby–Rubinfeld (BLR) linearity test,
for an arbitrary function `f : (ZMod 2)^m → ZMod 2`, as used in Appendix B.1 of
Amireddy–Behera–Srinivasan–Sudan–Willumsgaard: some linear `L` agrees with `f` with probability
at least the BLR acceptance probability. Unlike the folded version from the Dinur–Harsha–Kindler
development (`PCP.DHK.BLR.FoldedGlobalUpper`), no condition on `f` at zero is assumed. Over
`ZMod 2` every Fourier coefficient is real, which gives the Parseval identity
`∑_L f̂(L)² = 1`, agreement `(1 + f̂(L))/2` with `L`, and acceptance `(1 + ∑_L f̂(L)³)/2`.
-/

namespace PCP.ABSSW
section

open scoped ComplexConjugate

noncomputable section

/-- Over `ZMod 2`, the Fourier coefficient `foldedComplexCoeff f L` is real (equal to its
conjugate). -/
theorem foldedComplexCoeff_zmod2_conj {m : ℕ}
    (f : DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2)
    (L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :
    conj (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L) =
      DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  have hψ : ∀ a : ZMod 2, conj (ψ a) = ψ a := by
    intro a
    rw [← AddChar.inv_apply_eq_conj]
    rw [← AddChar.map_neg_eq_inv]
    rw [ZMod.neg_eq_self_mod_two]
  rw [DHK.HadLintest.BLRCharacters.foldedComplexCoeff, PCP.complexAvg]
  change star ((∑ x : DHK.HadLintest.HadAmbient (ZMod 2) m,
    ψ (f x - L x)) / (Fintype.card (DHK.HadLintest.HadAmbient (ZMod 2) m) : ℂ)) =
      (∑ x : DHK.HadLintest.HadAmbient (ZMod 2) m, ψ (f x - L x)) /
        (Fintype.card (DHK.HadLintest.HadAmbient (ZMod 2) m) : ℂ)
  rw [star_div₀, star_natCast, star_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _hx
  exact hψ _

/-- Parseval over `ZMod 2`: the squares of the real parts of the Fourier coefficients of `f`
sum to `1`. -/
theorem foldedComplexCoeff_zmod2_sum_sq {m : ℕ}
    (f : DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2) :
    letI : Fintype (DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
      Fintype.ofEquiv (DHK.HadLintest.HadAmbient (ZMod 2) m)
        (DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
    (∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
      (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (2 : ℕ)) = 1 := by
  let _ : Fintype (DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (DHK.HadLintest.HadAmbient (ZMod 2) m)
      (DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
  calc
    (∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (2 : ℕ)) =
      ∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        Complex.normSq (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L) := by
      apply Finset.sum_congr rfl
      intro L _hL
      have him := Complex.conj_eq_iff_im.mp (foldedComplexCoeff_zmod2_conj f L)
      rw [Complex.normSq_apply, him]
      ring
    _ = 1 := DHK.HadLintest.BLRCharacters.sum_normSq_foldedComplexCoeff_eq_one f

/-- The probability that `f` agrees with the linear map `L` is `(1 + f̂(L))/2`, with `f̂(L)` the
real part of the Fourier coefficient of `f` at `L`. -/
theorem linearAgreementProb_zmod2_eq_coeff {m : ℕ}
    (f : DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2)
    (L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :
    DHK.HadLintest.linearAgreementProb f L =
      (1 + (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re) / 2 := by
  apply Complex.ofReal_injective
  rw [DHK.HadLintest.BLRCharacters.linearAgreementProb_complex_eq_character_average]
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  have herase : (Finset.univ : Finset (ZMod 2)).erase 0 = {1} := by
    ext a
    fin_cases a <;> aesop
  have hzero : PCP.complexAvg (fun x : DHK.HadLintest.HadAmbient (ZMod 2) m =>
      ψ (0 * (f x - L x))) = 1 := by
    unfold PCP.complexAvg
    simp [AddChar.map_zero_eq_one]
  have hsum : (∑ a : ZMod 2,
      PCP.complexAvg (fun x : DHK.HadLintest.HadAmbient (ZMod 2) m =>
        ψ (a * (f x - L x)))) =
      1 + DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L := by
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod 2)))
      (a := 0) (f := fun a => PCP.complexAvg
        (fun x : DHK.HadLintest.HadAmbient (ZMod 2) m => ψ (a * (f x - L x))))
      (Finset.mem_univ 0), herase, Finset.sum_singleton, hzero]
    simp only [one_mul]
    rfl
  change (∑ a : ZMod 2,
      PCP.complexAvg (fun x : DHK.HadLintest.HadAmbient (ZMod 2) m =>
        ψ (a * (f x - L x)))) / (Fintype.card (ZMod 2) : ℂ) =
      ((1 + (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re) / 2 : ℝ)
  rw [hsum]
  have hreal : (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L : ℂ) =
      (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re := by
    exact (Complex.conj_eq_iff_re.mp (foldedComplexCoeff_zmod2_conj f L)).symm
  rw [hreal]
  norm_num [ZMod.card]

/-- The BLR acceptance probability of `f` over a uniform pair `(x, y)` is `(1 + ∑_L f̂(L)³)/2`. -/
theorem globalBLRAcceptProb_zmod2_eq_coeff {m : ℕ}
    (f : DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2) :
    letI : Fintype (DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
      Fintype.ofEquiv (DHK.HadLintest.HadAmbient (ZMod 2) m)
        (DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
    DHK.HadLintest.globalBLRAcceptProb f =
      (1 + ∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ)) / 2 := by
  let _ : Fintype (DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (DHK.HadLintest.HadAmbient (ZMod 2) m)
      (DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
  apply Complex.ofReal_injective
  rw [DHK.HadLintest.BLRCharacters.globalBLRAcceptProb_complex_eq_character_average]
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  let term : ZMod 2 → ℂ := fun a =>
    PCP.complexAvg (fun xy : DHK.HadLintest.HadAmbient (ZMod 2) m ×
      DHK.HadLintest.HadAmbient (ZMod 2) m =>
      ψ (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))
  have herase : (Finset.univ : Finset (ZMod 2)).erase 0 = {1} := by
    ext a
    fin_cases a <;> aesop
  have hzero : term 0 = 1 := by
    dsimp [term]
    unfold PCP.complexAvg
    simp [AddChar.map_zero_eq_one]
  have hterm_one : term 1 =
      ∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        ((DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ) : ℂ) := by
    dsimp [term]
    rw [DHK.HadLintest.BLRCharacters.globalBLRCharacterTerm_eq_fourierCoeff_cubic]
    let toChar :
        (DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) →
          AddChar (DHK.HadLintest.HadAmbient (ZMod 2) m) ℂ :=
      DHK.HadLintest.BLRCharacters.hadLinearAddChar (F := ZMod 2) (m := m)
    have hbij : Function.Bijective toChar :=
      ⟨DHK.HadLintest.BLRCharacters.hadLinearAddChar_injective (F := ZMod 2) (m := m),
        DHK.HadLintest.BLRCharacters.hadLinearAddChar_surjective (F := ZMod 2) (m := m)⟩
    calc
      (∑ χ : AddChar (DHK.HadLintest.HadAmbient (ZMod 2) m) ℂ,
          PCP.addCharFourierCoeff (DHK.HadLintest.BLRCharacters.blrPhase f 1) χ *
            PCP.addCharFourierCoeff (DHK.HadLintest.BLRCharacters.blrPhase f 1) χ *
              conj (PCP.addCharFourierCoeff
                (DHK.HadLintest.BLRCharacters.blrPhase f 1) χ)) =
          ∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
            PCP.addCharFourierCoeff
              (DHK.HadLintest.BLRCharacters.blrPhase f 1) (toChar L) *
              PCP.addCharFourierCoeff
              (DHK.HadLintest.BLRCharacters.blrPhase f 1) (toChar L) *
              conj (PCP.addCharFourierCoeff
                (DHK.HadLintest.BLRCharacters.blrPhase f 1) (toChar L)) := by
        symm
        exact Fintype.sum_bijective toChar hbij _ _ (fun _ => rfl)
      _ = ∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
          ((DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro L _hL
        change
          PCP.addCharFourierCoeff
              (DHK.HadLintest.BLRCharacters.blrPhase f 1)
              (DHK.HadLintest.BLRCharacters.hadLinearAddChar L) *
            PCP.addCharFourierCoeff
              (DHK.HadLintest.BLRCharacters.blrPhase f 1)
              (DHK.HadLintest.BLRCharacters.hadLinearAddChar L) *
              conj (PCP.addCharFourierCoeff
                (DHK.HadLintest.BLRCharacters.blrPhase f 1)
                (DHK.HadLintest.BLRCharacters.hadLinearAddChar L)) = _
        rw [DHK.HadLintest.BLRCharacters.addCharFourierCoeff_blrPhase_one_hadLinearAddChar_eq_foldedComplexCoeff]
        rw [foldedComplexCoeff_zmod2_conj f L]
        have hreal : (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L : ℂ) =
            (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re := by
          exact (Complex.conj_eq_iff_re.mp (foldedComplexCoeff_zmod2_conj f L)).symm
        rw [hreal]
        simp only [Complex.ofReal_re]
        ring
  change (∑ a : ZMod 2, term a) / (Fintype.card (ZMod 2) : ℂ) =
      ((1 + ∑ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
        (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re ^ (3 : ℕ)) / 2 : ℝ)
  rw [← Finset.add_sum_erase (s := (Finset.univ : Finset (ZMod 2)))
      (a := 0) (f := term) (Finset.mem_univ 0), herase,
    Finset.sum_singleton, hzero, hterm_one]
  norm_num [ZMod.card]

/-- The BLR theorem over `ZMod 2`: for every `f : (ZMod 2)^m → ZMod 2` there is a linear `L` whose
agreement probability with `f` is at least the BLR acceptance probability of `f`. -/
theorem exists_linear_globalBLRAcceptProb_le_linearAgreementProb_zmod2
    {m : ℕ}
    (f : DHK.HadLintest.HadAmbient (ZMod 2) m → ZMod 2) :
    ∃ L : DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2,
      DHK.HadLintest.globalBLRAcceptProb f ≤ DHK.HadLintest.linearAgreementProb f L := by
  let _ : Fintype (DHK.HadLintest.HadAmbient (ZMod 2) m →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (DHK.HadLintest.HadAmbient (ZMod 2) m)
      (DHK.HadLintest.hadAmbientDualEquiv (ZMod 2) m).toEquiv
  refine DHK.HadLintest.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_of_foldedFourierCoefficients
    f (fun L => (DHK.HadLintest.BLRCharacters.foldedComplexCoeff f L).re)
    (foldedComplexCoeff_zmod2_sum_sq f) ?_ ?_
  · convert globalBLRAcceptProb_zmod2_eq_coeff f using 1;
      norm_num [ZMod.card]
  · intro L
    convert linearAgreementProb_zmod2_eq_coeff f L using 1;
      norm_num [ZMod.card]

end

end
end PCP.ABSSW
