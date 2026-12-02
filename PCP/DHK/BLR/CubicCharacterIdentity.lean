import PCP.LDT.Fourier.Variance

/-!
# Cubic character identity for finite-field BLR

This file proves the abstract additive-character calculation behind the
BLR (Blum–Luby–Rubinfeld) cubic identity. If a complex-valued function on a finite additive
group is expanded in the additive-character basis, then the average of
`g x * g y * conj (g (x + y))` is the diagonal cubic sum of its coefficients.
-/

namespace PCP.DHK
namespace ReedMuller
namespace LDT


open scoped BigOperators ComplexConjugate

noncomputable section

variable {G H : Type*}

namespace complexAvg

/-- Product averages factor for separated complex-valued functions. -/
theorem prod_mul [Fintype G] [Fintype H] [Nonempty G] [Nonempty H]
    (f : G → ℂ) (h : H → ℂ) :
    complexAvg (fun xy : G × H => f xy.1 * h xy.2) =
      complexAvg f * complexAvg h := by
  classical
  have hG : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold complexAvg
  calc
    (∑ xy : G × H, f xy.1 * h xy.2) / (Fintype.card (G × H) : ℂ)
        =
      (∑ x : G, f x * ∑ y : H, h y) /
        ((Fintype.card G : ℂ) * (Fintype.card H : ℂ)) := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.card_prod, Nat.cast_mul]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [Finset.mul_sum]
    _ =
      ((∑ x : G, f x) * ∑ y : H, h y) /
        ((Fintype.card G : ℂ) * (Fintype.card H : ℂ)) := by
        rw [Finset.sum_mul]
    _ =
      (∑ ω : G, f ω) / (Fintype.card G : ℂ) *
        ((∑ ω : H, h ω) / (Fintype.card H : ℂ)) := by
        field_simp [hG, hH]

end complexAvg

variable [AddCommGroup G] [Fintype G]

/--
The BLR character kernel is diagonal: averaging
`ψ x * η y * conj (χ (x + y))` over `(x,y)` keeps exactly the terms
`ψ = χ` and `η = χ`.
-/
theorem complexAvg_addChar_mul_mul_conj_add_eq_ite
    (ψ η χ : AddChar G ℂ) :
    complexAvg (fun xy : G × G => ψ xy.1 * η xy.2 * conj (χ (xy.1 + xy.2))) =
      if ψ = χ ∧ η = χ then 1 else 0 := by
  classical
  calc
    complexAvg (fun xy : G × G => ψ xy.1 * η xy.2 * conj (χ (xy.1 + xy.2)))
        =
      complexAvg (fun xy : G × G =>
        (ψ xy.1 * conj (χ xy.1)) * (η xy.2 * conj (χ xy.2))) := by
        apply congrArg complexAvg
        funext xy
        rw [AddChar.map_add_eq_mul, map_mul]
        ring
    _ =
      complexAvg (fun x : G => ψ x * conj (χ x)) *
        complexAvg (fun y : G => η y * conj (χ y)) := by
        have : Nonempty G := ⟨0⟩
        exact complexAvg.prod_mul
          (fun x : G => ψ x * conj (χ x))
          (fun y : G => η y * conj (χ y))
    _ =
      (if χ = ψ then 1 else 0) * (if χ = η then 1 else 0) := by
        have hψ :
            complexAvg (fun x : G => ψ x * conj (χ x)) =
              if χ = ψ then 1 else 0 := by
          rw [← complexAvg_conj_mul_addChar_eq_ite χ ψ]
          apply congrArg complexAvg
          funext x
          ring
        have hη :
            complexAvg (fun y : G => η y * conj (χ y)) =
              if χ = η then 1 else 0 := by
          rw [← complexAvg_conj_mul_addChar_eq_ite χ η]
          apply congrArg complexAvg
          funext y
          ring
        rw [hψ, hη]
    _ = if ψ = χ ∧ η = χ then 1 else 0 := by
        by_cases hψ : ψ = χ
        · by_cases hη : η = χ
          · simp [hψ, hη]
          · simp [hψ, hη, Ne.symm hη]
        · simp [hψ, Ne.symm hψ]

/--
Abstract cubic BLR identity for an additive-character coefficient expansion.
This is the Fourier-side calculation for the phase
`g x * g y * conj (g (x + y))`.
-/
theorem complexAvg_expansion_mul_expansion_mul_conj_expansion_add
    (c : AddChar G ℂ → ℂ) :
    complexAvg
      (fun xy : G × G =>
        characterCoeffExpansion c xy.1 *
          characterCoeffExpansion c xy.2 *
            conj (characterCoeffExpansion c (xy.1 + xy.2))) =
      ∑ ψ : AddChar G ℂ, c ψ * c ψ * conj (c ψ) := by
  classical
  calc
    complexAvg
        (fun xy : G × G =>
          characterCoeffExpansion c xy.1 *
            characterCoeffExpansion c xy.2 *
              conj (characterCoeffExpansion c (xy.1 + xy.2)))
        =
      complexAvg
        (fun xy : G × G =>
          ∑ χ : AddChar G ℂ, ∑ η : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
            (c ψ * c η * conj (c χ)) *
              (ψ xy.1 * η xy.2 * conj (χ (xy.1 + xy.2)))) := by
        apply congrArg complexAvg
        funext xy
        simp only [characterCoeffExpansion, map_sum]
        simp [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro χ _hχ
        refine Finset.sum_congr rfl ?_
        intro η _hη
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        ring_nf
    _ =
      ∑ χ : AddChar G ℂ, ∑ η : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
        complexAvg
          (fun xy : G × G =>
            (c ψ * c η * conj (c χ)) *
              (ψ xy.1 * η xy.2 * conj (χ (xy.1 + xy.2)))) := by
        rw [complexAvg.sum]
        refine Finset.sum_congr rfl ?_
        intro χ _hχ
        rw [complexAvg.sum]
        refine Finset.sum_congr rfl ?_
        intro η _hη
        rw [complexAvg.sum]
    _ =
      ∑ χ : AddChar G ℂ, ∑ η : AddChar G ℂ, ∑ ψ : AddChar G ℂ,
        (c ψ * c η * conj (c χ)) *
          (if ψ = χ ∧ η = χ then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro χ _hχ
        refine Finset.sum_congr rfl ?_
        intro η _hη
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        rw [complexAvg.const_mul, complexAvg_addChar_mul_mul_conj_add_eq_ite]
    _ = ∑ ψ : AddChar G ℂ, c ψ * c ψ * conj (c ψ) := by
        refine Finset.sum_congr rfl ?_
        intro χ _hχ
        rw [Finset.sum_eq_single χ]
        · rw [Finset.sum_eq_single χ]
          · simp
          · intro ψ _hψ hψχ
            by_cases h : ψ = χ
            · exact False.elim (hψχ h)
            · simp [h]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ χ))
        · intro η _hη hηψ
          rw [Finset.sum_eq_zero]
          intro ψ _hψ
          by_cases hψχ : ψ = χ
          · have hηχ : η ≠ χ := by
              intro hηχ
              exact hηψ hηχ
            simp [hψχ, hηχ]
          · simp [hψχ]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ χ))

/--
Function form of the cubic BLR identity, using the Fourier coefficients of an
arbitrary complex-valued function.
-/
theorem complexAvg_mul_mul_conj_add_eq_sum_fourierCoeff_cubic
    (g : G → ℂ) :
    complexAvg (fun xy : G × G => g xy.1 * g xy.2 * conj (g (xy.1 + xy.2))) =
      ∑ ψ : AddChar G ℂ,
        addCharFourierCoeff g ψ * addCharFourierCoeff g ψ *
          conj (addCharFourierCoeff g ψ) := by
  rw [← complexAvg_expansion_mul_expansion_mul_conj_expansion_add
    (c := addCharFourierCoeff g)]
  apply congrArg complexAvg
  funext xy
  rw [characterCoeffExpansion_addCharFourierCoeff,
    characterCoeffExpansion_addCharFourierCoeff,
    characterCoeffExpansion_addCharFourierCoeff]

end

end LDT
end ReedMuller
end PCP.DHK
