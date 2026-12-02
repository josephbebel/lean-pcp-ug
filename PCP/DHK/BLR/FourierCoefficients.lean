import PCP.DHK.HadLintest.LineTestInverse

/-!
# Fourier-coefficient algebra for the finite-field BLR upper bound

This file proves the cubic inequality behind the upper half of Theorem 22 of Moshkovitz–Raz
(MR), the finite-field Blum–Luby–Rubinfeld (BLR) theorem: if real coefficients `c_L` satisfy
`∑_L c_L² = 1` and express the BLR acceptance probability and the linear agreements by the
formulas `BLR(f) = (1 + (|F| - 1) ∑_L c_L³) / |F|` and `Pr[f = L] = (1 + (|F| - 1) c_L) / |F|`,
then `BLR(f)` is at most the agreement of `f` with some linear functional.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F]
variable [Fintype (HadAmbient F m →ₗ[F] F)]

/--
The coefficient inequality behind the upper half of MR's finite-field BLR theorem: if `Lmax`
maximizes the coefficients `c L`, `∑_L c_L² = 1`, the BLR acceptance probability is
`(1 + (|F| - 1) ∑_L c_L³) / |F|`, and the agreement with `Lmax` is
`(1 + (|F| - 1) c_Lmax) / |F|`, then the BLR acceptance probability is at most the agreement
with `Lmax`.
-/
theorem globalBLRAcceptProb_le_linearAgreementProb_of_foldedFourierCoefficients
    (f : HadAmbient F m → F)
    (c : (HadAmbient F m →ₗ[F] F) → ℝ)
    (Lmax : HadAmbient F m →ₗ[F] F)
    (hmax : ∀ L, c L ≤ c Lmax)
    (hsq : (∑ L : HadAmbient F m →ₗ[F] F, c L ^ (2 : ℕ)) = 1)
    (hblr :
      globalBLRAcceptProb f =
        (1 + ((Fintype.card F : ℝ) - 1) *
          ∑ L : HadAmbient F m →ₗ[F] F, c L ^ (3 : ℕ)) /
            (Fintype.card F : ℝ))
    (hlin :
      linearAgreementProb f Lmax =
        (1 + ((Fintype.card F : ℝ) - 1) * c Lmax) /
          (Fintype.card F : ℝ)) :
    globalBLRAcceptProb f ≤ linearAgreementProb f Lmax := by
  classical
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hqminus_nonneg : 0 ≤ q - 1 := by
    have hq_one : 1 < q := by
      dsimp [q]
      exact_mod_cast (Fintype.one_lt_card (α := F))
    linarith
  have hcube_le :
      (∑ L : HadAmbient F m →ₗ[F] F, c L ^ (3 : ℕ)) ≤ c Lmax := by
    calc
      (∑ L : HadAmbient F m →ₗ[F] F, c L ^ (3 : ℕ)) ≤
          ∑ L : HadAmbient F m →ₗ[F] F, c Lmax * c L ^ (2 : ℕ) := by
        apply Finset.sum_le_sum
        intro L _hL
        have hsq_nonneg : 0 ≤ c L ^ (2 : ℕ) := sq_nonneg (c L)
        nlinarith [hmax L]
      _ = c Lmax * ∑ L : HadAmbient F m →ₗ[F] F, c L ^ (2 : ℕ) := by
        rw [Finset.mul_sum]
      _ = c Lmax := by
        rw [hsq, mul_one]
  have hmul := mul_le_mul_of_nonneg_left hcube_le hqminus_nonneg
  rw [hblr, hlin]
  apply div_le_div_of_nonneg_right
  · nlinarith
  · exact le_of_lt hq_pos

/--
Existential form of the BLR upper coefficient inequality: under the coefficient identities, some
linear functional (a maximizer of the coefficients) has agreement at least the BLR acceptance
probability.
-/
theorem exists_linear_globalBLRAcceptProb_le_linearAgreementProb_of_foldedFourierCoefficients
    (f : HadAmbient F m → F)
    (c : (HadAmbient F m →ₗ[F] F) → ℝ)
    (hsq : (∑ L : HadAmbient F m →ₗ[F] F, c L ^ (2 : ℕ)) = 1)
    (hblr :
      globalBLRAcceptProb f =
        (1 + ((Fintype.card F : ℝ) - 1) *
          ∑ L : HadAmbient F m →ₗ[F] F, c L ^ (3 : ℕ)) /
            (Fintype.card F : ℝ))
    (hlin :
      ∀ L : HadAmbient F m →ₗ[F] F,
        linearAgreementProb f L =
          (1 + ((Fintype.card F : ℝ) - 1) * c L) /
            (Fintype.card F : ℝ)) :
    ∃ L : HadAmbient F m →ₗ[F] F,
      globalBLRAcceptProb f ≤ linearAgreementProb f L := by
  classical
  obtain ⟨Lmax, _hLmax_mem, hmax⟩ :=
    Finset.exists_max_image
      (s := (Finset.univ : Finset (HadAmbient F m →ₗ[F] F))) (f := c)
      (Finset.univ_nonempty)
  refine ⟨Lmax, ?_⟩
  exact globalBLRAcceptProb_le_linearAgreementProb_of_foldedFourierCoefficients
    (F := F) (m := m) f c Lmax
    (fun L => hmax L (Finset.mem_univ L)) hsq hblr (hlin Lmax)

end HadLintest

end

end PCP.DHK
